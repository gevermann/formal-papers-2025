/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor I. Korzyuk, Jan V. Rudzko,
   Vladislav V. Kolyachko, "A Mixed Problem for the Wave Equation in a Curvilinear Half-Strip with
   Discontinuous Initial Data", arXiv:2507.08859 (v1), https://arxiv.org/abs/2507.08859, DOI:
   10.29235/1561-2430-2025-61-3-183-194. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Countable Piecewise Gluing and `C²` Knot-Matching Criteria on Half-Lines

This module constructs countable piecewise-glued profiles on unbounded real half-lines `[z 0, ∞)`
and `(-∞, w 0]` from sequences of compact-interval pieces, and proves sharp necessary and
sufficient knot-matching criteria for `C⁰` and `C²` regularity (`arXiv:2507.08859v1`):

1. **Right half-line countable gluing (`glueRightSeq`)**: assembles pieces `P k` defined on
   `[z k, z (k + 1)]` along a strictly increasing divergent knot sequence `z : ℕ → ℝ` into a
   single profile on `[z 0, ∞)`, with piece evaluation on `(-∞, z 1]`, `(z k, z (k + 1)]`,
   `(z k, z (k + 1))`, and (under knot-value matching) `[z k, z (k + 1)]`, constant-shift
   covariance, `C⁰([z 0, ∞))` equivalence (`continuousOn_glueRightSeq_iff`), compact-piece `C²`
   preservation, and the sharp `C²([z 0, ∞))` equivalence (`contDiffOn_two_glueRightSeq_iff`)
   matching 0th, 1st, and 2nd `derivWithin`s at every interior knot `z (k + 1)`.
2. **Left half-line countable gluing (`glueLeftSeq`)**: dual reflection construction assembling
   pieces `G k` defined on `[w (k + 1), w k]` along a strictly decreasing divergent knot sequence
   `w : ℕ → ℝ` into a profile on `(-∞, w 0]`, with complete parallel evaluation, `C⁰`, and sharp
   `C²` knot-matching theorems (`continuousOn_glueLeftSeq_iff`, `contDiffOn_two_glueLeftSeq_iff`).

## Main declarations

* `Papers.arxiv_2507_08859.glueRightSeq`, `Papers.arxiv_2507_08859.glueRightSeq_eq_zero_piece`,
  `Papers.arxiv_2507_08859.glueRightSeq_eq_on_Ioc`,
  `Papers.arxiv_2507_08859.glueRightSeq_eq_on_Ioo`,
  `Papers.arxiv_2507_08859.glueRightSeq_eq_on_Icc`,
  `Papers.arxiv_2507_08859.continuousOn_glueRightSeq_iff`,
  `Papers.arxiv_2507_08859.contDiffOn_two_glueRightSeq_Icc`,
  `Papers.arxiv_2507_08859.derivWithin_glueRightSeq_Ici`,
  `Papers.arxiv_2507_08859.derivWithin_twice_glueRightSeq_Ici`,
  `Papers.arxiv_2507_08859.contDiffOn_two_glueRightSeq_iff`
* `Papers.arxiv_2507_08859.glueLeftSeq`, `Papers.arxiv_2507_08859.glueLeftSeq_eq_zero_piece`,
  `Papers.arxiv_2507_08859.glueLeftSeq_eq_on_Ico`,
  `Papers.arxiv_2507_08859.glueLeftSeq_eq_on_Ioo`,
  `Papers.arxiv_2507_08859.glueLeftSeq_eq_on_Icc`,
  `Papers.arxiv_2507_08859.continuousOn_glueLeftSeq_iff`,
  `Papers.arxiv_2507_08859.contDiffOn_two_glueLeftSeq_Icc`,
  `Papers.arxiv_2507_08859.derivWithin_glueLeftSeq_Iic`,
  `Papers.arxiv_2507_08859.derivWithin_twice_glueLeftSeq_Iic`,
  `Papers.arxiv_2507_08859.contDiffOn_two_glueLeftSeq_iff`

## Source correspondence

* `KRK_preprint_vesti.tex` (`arXiv:2507.08859v1`):
  * Section 3, Eqs. (11)–(12), (19)–(22), Assertions 6–7, and Theorem 1:
    `Papers.arxiv_2507_08859.glueRightSeq`, `Papers.arxiv_2507_08859.glueLeftSeq`,
    `Papers.arxiv_2507_08859.continuousOn_glueRightSeq_iff`,
    `Papers.arxiv_2507_08859.contDiffOn_two_glueRightSeq_iff`,
    `Papers.arxiv_2507_08859.continuousOn_glueLeftSeq_iff`,
    `Papers.arxiv_2507_08859.contDiffOn_two_glueLeftSeq_iff`.
  * Section 4, Eqs. (27)–(28), (38)–(40), and Theorem 2:
    piecewise continuity and piecewise `C²` gluing on subdivided characteristic intervals.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_08859

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Two-Interval Pasting Helpers -/

section TwoIntervalPaste

private lemma continuousOn_Icc_paste {a b c : ℝ} (hab : a < b) (hbc : b < c) {F : ℝ → ℝ}
    (h1 : ContinuousOn F (Icc a b)) (h2 : ContinuousOn F (Icc b c)) :
    ContinuousOn F (Icc a c) := by
  intro x hx
  rcases lt_trichotomy x b with hlt | rfl | hgt
  · exact (h1 x ⟨hx.1, hlt.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hlt, fun _ ⟨hyb, hy⟩ ↦ ⟨hy.1, hyb.le⟩⟩)
  · rw [← Icc_union_Icc_eq_Icc hab.le hbc.le, continuousWithinAt_union]
    exact ⟨h1 x ⟨hab.le, le_rfl⟩, h2 x ⟨le_rfl, hbc.le⟩⟩
  · exact (h2 x ⟨hgt.le, hx.2⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Ioi b, isOpen_Ioi, hgt, fun _ ⟨hby, hy⟩ ↦ ⟨hby.le, hy.2⟩⟩)

private lemma hasDerivWithinAt_Icc_paste {a b c : ℝ} (hab : a < b) (hbc : b < c) {F F' : ℝ → ℝ}
    (h1 : ∀ x ∈ Icc a b, HasDerivWithinAt F (F' x) (Icc a b) x)
    (h2 : ∀ x ∈ Icc b c, HasDerivWithinAt F (F' x) (Icc b c) x) :
    ∀ x ∈ Icc a c, HasDerivWithinAt F (F' x) (Icc a c) x := by
  intro x hx
  rcases lt_trichotomy x b with hlt | rfl | hgt
  · exact (h1 x ⟨hx.1, hlt.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hlt, fun _ ⟨hyb, hy⟩ ↦ ⟨hy.1, hyb.le⟩⟩)
  · rw [← Icc_union_Icc_eq_Icc hab.le hbc.le]
    exact (h1 x ⟨hab.le, le_rfl⟩).union (h2 x ⟨le_rfl, hbc.le⟩)
  · exact (h2 x ⟨hgt.le, hx.2⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Ioi b, isOpen_Ioi, hgt, fun _ ⟨hby, hy⟩ ↦ ⟨hby.le, hy.2⟩⟩)

private lemma contDiffOn_one_Icc_paste {a b c : ℝ} (hab : a < b) (hbc : b < c) {F : ℝ → ℝ}
    (h1 : ContDiffOn ℝ 1 F (Icc a b)) (h2 : ContDiffOn ℝ 1 F (Icc b c))
    (hd : derivWithin F (Icc b c) b = derivWithin F (Icc a b) b) :
    ContDiffOn ℝ 1 F (Icc a c) ∧
      EqOn (derivWithin F (Icc a c)) (derivWithin F (Icc a b)) (Icc a b) ∧
      EqOn (derivWithin F (Icc a c)) (derivWithin F (Icc b c)) (Icc b c) := by
  let F' : ℝ → ℝ := fun x ↦ if x ≤ b then derivWithin F (Icc a b) x else derivWithin F (Icc b c) x
  have hF'1 : EqOn F' (derivWithin F (Icc a b)) (Icc a b) := fun x hx ↦ by simp [F', hx.2]
  have hF'2 : EqOn F' (derivWithin F (Icc b c)) (Icc b c) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · simp [F', hd]
    · simp [F', not_le.mpr hgt]
  have hd1 : ∀ x ∈ Icc a b, HasDerivWithinAt F (F' x) (Icc a b) x := fun x hx ↦ by
    rw [hF'1 hx]; exact (h1.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hd2 : ∀ x ∈ Icc b c, HasDerivWithinAt F (F' x) (Icc b c) x := fun x hx ↦ by
    rw [hF'2 hx]; exact (h2.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hpaste := hasDerivWithinAt_Icc_paste hab hbc hd1 hd2
  have huniq := uniqueDiffOn_Icc (hab.trans hbc)
  have hder : ∀ x ∈ Icc a c, derivWithin F (Icc a c) x = F' x := fun x hx ↦
    (hpaste x hx).derivWithin (huniq x hx)
  have hcF' : ContinuousOn F' (Icc a c) := continuousOn_Icc_paste hab hbc
    ((h1.derivWithin (uniqueDiffOn_Icc hab) (m := 0) le_rfl).continuousOn.congr hF'1)
    ((h2.derivWithin (uniqueDiffOn_Icc hbc) (m := 0) le_rfl).continuousOn.congr hF'2)
  refine ⟨(contDiffOn_one_iff_derivWithin huniq).mpr
    ⟨fun x hx ↦ (hpaste x hx).differentiableWithinAt, hcF'.congr hder⟩, ?_, ?_⟩
  · exact fun x hx ↦ (hder x ⟨hx.1, hx.2.trans hbc.le⟩).trans (hF'1 hx)
  · exact fun x hx ↦ (hder x ⟨hab.le.trans hx.1, hx.2⟩).trans (hF'2 hx)

private lemma contDiffOn_two_Icc_paste {a b c : ℝ} (hab : a < b) (hbc : b < c) {F : ℝ → ℝ}
    (h1 : ContDiffOn ℝ 2 F (Icc a b)) (h2 : ContDiffOn ℝ 2 F (Icc b c))
    (hd1 : derivWithin F (Icc b c) b = derivWithin F (Icc a b) b)
    (hd2 : derivWithin (derivWithin F (Icc b c)) (Icc b c) b =
      derivWithin (derivWithin F (Icc a b)) (Icc a b) b) :
    ContDiffOn ℝ 2 F (Icc a c) := by
  obtain ⟨hc1, heq1, heq2⟩ := contDiffOn_one_Icc_paste hab hbc
    (h1.of_le (by norm_num)) (h2.of_le (by norm_num)) hd1
  have hF'1 : ContDiffOn ℝ 1 (derivWithin F (Icc a c)) (Icc a b) :=
    (h1.derivWithin (uniqueDiffOn_Icc hab) (m := 1) (by norm_num)).congr heq1
  have hF'2 : ContDiffOn ℝ 1 (derivWithin F (Icc a c)) (Icc b c) :=
    (h2.derivWithin (uniqueDiffOn_Icc hbc) (m := 1) (by norm_num)).congr heq2
  have hd2' : derivWithin (derivWithin F (Icc a c)) (Icc b c) b =
      derivWithin (derivWithin F (Icc a c)) (Icc a b) b := by
    rw [derivWithin_congr heq2 (heq2 ⟨le_rfl, hbc.le⟩),
      derivWithin_congr heq1 (heq1 ⟨hab.le, le_rfl⟩), hd2]
  obtain ⟨hc1', _, _⟩ := contDiffOn_one_Icc_paste hab hbc hF'1 hF'2 hd2'
  rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc (hab.trans hbc))]
  exact ⟨hc1.differentiableOn one_ne_zero, by simp, hc1'⟩

end TwoIntervalPaste

/-! ### 2. Countable Gluing on the Right Half-Line `[z 0, ∞)` -/

section GlueRightSeq

/-- Countable piecewise gluing on `[z 0, ∞)`: selects `P k x` for the least index `k : ℕ` with
`x ≤ z (k + 1)`, defaulting to `P 0 x` if no such index exists. -/
noncomputable def glueRightSeq (z : ℕ → ℝ) (P : ℕ → ℝ → ℝ) (x : ℝ) : ℝ :=
  @dite _ (∃ k : ℕ, x ≤ z (k + 1)) (Classical.propDecidable _)
    (fun h ↦ P (Nat.find h) x) (fun _ ↦ P 0 x)

/-- Definitional unfolding of `Papers.arxiv_2507_08859.glueRightSeq`. -/
theorem glueRightSeq_def (z : ℕ → ℝ) (P : ℕ → ℝ → ℝ) (x : ℝ) :
    glueRightSeq z P x =
      @dite _ (∃ k : ℕ, x ≤ z (k + 1)) (Classical.propDecidable _)
        (fun h ↦ P (Nat.find h) x) (fun _ ↦ P 0 x) := rfl

/-- For `x ≤ z 1`, `glueRightSeq z P x` evaluates to the initial piece `P 0 x`. -/
theorem glueRightSeq_eq_zero_piece {z : ℕ → ℝ} {P : ℕ → ℝ → ℝ} {x : ℝ} (hx : x ≤ z 1) :
    glueRightSeq z P x = P 0 x := by
  have hex : ∃ k : ℕ, x ≤ z (k + 1) := ⟨0, hx⟩
  have h0 : Nat.find hex = 0 := Nat.le_zero.mp (Nat.find_min' hex hx)
  simp only [glueRightSeq_def, hex, ↓reduceDIte, h0]

/-- On `[z 0, z 1]`, `glueRightSeq z P` agrees with `P 0`. -/
theorem glueRightSeq_eq_on_Icc_zero {z : ℕ → ℝ} {P : ℕ → ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Icc (z 0) (z 1)) :
    glueRightSeq z P x = P 0 x :=
  glueRightSeq_eq_zero_piece hx.2

/-- On `(z k, z (k + 1)]` (`StrictMono z`), `glueRightSeq z P` evaluates to `P k`. -/
theorem glueRightSeq_eq_on_Ioc {z : ℕ → ℝ} (hz : StrictMono z) (P : ℕ → ℝ → ℝ) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioc (z k) (z (k + 1))) :
    glueRightSeq z P x = P k x := by
  have hex : ∃ j : ℕ, x ≤ z (j + 1) := ⟨k, hx.2⟩
  have hle : Nat.find hex ≤ k := Nat.find_min' hex hx.2
  have hge : k ≤ Nat.find hex := by
    by_contra hlt
    have hzk : z (Nat.find hex + 1) ≤ z k := hz.monotone (Nat.succ_le_of_lt (lt_of_not_ge hlt))
    exact not_lt_of_ge ((Nat.find_spec hex).trans hzk) hx.1
  simp only [glueRightSeq_def, hex, ↓reduceDIte, le_antisymm hle hge]

/-- On `(z k, z (k + 1))` (`StrictMono z`), `glueRightSeq z P` evaluates to `P k`. -/
theorem glueRightSeq_eq_on_Ioo {z : ℕ → ℝ} (hz : StrictMono z) (P : ℕ → ℝ → ℝ) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (z k) (z (k + 1))) :
    glueRightSeq z P x = P k x :=
  glueRightSeq_eq_on_Ioc hz P k (Ioo_subset_Ioc_self hx)

/-- When adjacent pieces agree at every interior knot `z (j + 1)`, `glueRightSeq z P` agrees with
`P k` on the full closed interval `[z k, z (k + 1)]`. -/
theorem glueRightSeq_eq_on_Icc {z : ℕ → ℝ} (hz : StrictMono z) {P : ℕ → ℝ → ℝ}
    (hmatch : ∀ j : ℕ, P (j + 1) (z (j + 1)) = P j (z (j + 1))) (k : ℕ) {x : ℝ}
    (hx : x ∈ Icc (z k) (z (k + 1))) :
    glueRightSeq z P x = P k x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · cases k with
    | zero => exact glueRightSeq_eq_zero_piece (hz Nat.zero_lt_one).le
    | succ j =>
      rw [glueRightSeq_eq_on_Ioc hz P j ⟨hz (Nat.lt_succ_self j), le_rfl⟩, hmatch j]
  · exact glueRightSeq_eq_on_Ioc hz P k ⟨hgt, hx.2⟩

@[simp]
theorem glueRightSeq_add_const (z : ℕ → ℝ) (P : ℕ → ℝ → ℝ) (c x : ℝ) :
    glueRightSeq z (fun k y ↦ P k y + c) x = glueRightSeq z P x + c := by
  rw [glueRightSeq_def, glueRightSeq_def]; split_ifs <;> rfl

@[simp]
theorem glueRightSeq_sub_const (z : ℕ → ℝ) (P : ℕ → ℝ → ℝ) (c x : ℝ) :
    glueRightSeq z (fun k y ↦ P k y - c) x = glueRightSeq z P x - c := by
  rw [glueRightSeq_def, glueRightSeq_def]; split_ifs <;> rfl

private lemma exists_mem_Ico_of_strictMono_tendsto {z : ℕ → ℝ} (hz : StrictMono z)
    (htend : Tendsto z atTop atTop) {x : ℝ} (hx : z 1 ≤ x) :
    ∃ k : ℕ, x ∈ Ico (z (k + 1)) (z (k + 2)) := by
  have hex : ∃ m : ℕ, x < z (m + 1) := by
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend (x + 1)).exists
    exact ⟨N, by linarith [hz (Nat.lt_succ_self N)]⟩
  have hm_spec : x < z (Nat.find hex + 1) := Nat.find_spec hex
  rcases hm : Nat.find hex with _ | k
  · rw [hm] at hm_spec; exact absurd hm_spec (not_lt_of_ge hx)
  · have hlt_find : k < Nat.find hex := by rw [hm]; exact Nat.lt_succ_self k
    rw [hm] at hm_spec
    exact ⟨k, not_lt.mp (Nat.find_min hex hlt_find), hm_spec⟩

/-- **Necessary and sufficient `C⁰([z 0, ∞))` knot-matching criterion**: for continuous pieces
`P k` on `[z k, z (k + 1)]` along a strictly increasing divergent sequence `z`, `glueRightSeq z P`
is continuous on `[z 0, ∞)` if and only if adjacent pieces agree at every interior knot
`z (k + 1)`. -/
theorem continuousOn_glueRightSeq_iff {z : ℕ → ℝ} (hz : StrictMono z)
    (htend : Tendsto z atTop atTop) {P : ℕ → ℝ → ℝ}
    (hP : ∀ k : ℕ, ContinuousOn (P k) (Icc (z k) (z (k + 1)))) :
    ContinuousOn (glueRightSeq z P) (Ici (z 0)) ↔
      ∀ k : ℕ, P (k + 1) (z (k + 1)) = P k (z (k + 1)) := by
  constructor
  · intro hcont k
    have heq : ∀ j : ℕ, EqOn (glueRightSeq z P) (P j) (Icc (z j) (z (j + 1))) := fun j ↦ by
      have hsub : Icc (z j) (z (j + 1)) ⊆ Ici (z 0) := fun _ hy ↦
        (hz.monotone (Nat.zero_le j)).trans hy.1
      have hlt : z j < z (j + 1) := hz (Nat.lt_succ_self j)
      have heq_oo : EqOn (glueRightSeq z P) (P j) (Ioo (z j) (z (j + 1))) :=
        fun _ hy ↦ glueRightSeq_eq_on_Ioo hz P j hy
      exact heq_oo.of_subset_closure (hcont.mono hsub) (hP j) Ioo_subset_Icc_self
        (closure_Ioo hlt.ne).ge
    have h1 := heq (k + 1) ⟨le_rfl, (hz (Nat.lt_succ_self (k + 1))).le⟩
    have h2 := heq k ⟨(hz (Nat.lt_succ_self k)).le, le_rfl⟩
    exact h1.symm.trans h2
  · intro hmatch x hx
    rcases lt_or_ge x (z 1) with hlt | hge
    · have h0 : ContinuousOn (glueRightSeq z P) (Icc (z 0) (z 1)) :=
        (hP 0).congr fun _ hy ↦ glueRightSeq_eq_on_Icc hz hmatch 0 hy
      exact (h0 x ⟨hx, hlt.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio (z 1), isOpen_Iio, hlt, fun _ ⟨hy1, hy⟩ ↦ ⟨hy, hy1.le⟩⟩)
    · obtain ⟨k, hk⟩ := exists_mem_Ico_of_strictMono_tendsto hz htend hge
      have hzk : z k < z (k + 1) := hz (Nat.lt_succ_self k)
      have hzk1 : z (k + 1) < z (k + 2) := hz (Nat.lt_succ_self (k + 1))
      have hpaste : ContinuousOn (glueRightSeq z P) (Icc (z k) (z (k + 2))) :=
        continuousOn_Icc_paste hzk hzk1
          ((hP k).congr fun _ hy ↦ glueRightSeq_eq_on_Icc hz hmatch k hy)
          ((hP (k + 1)).congr fun _ hy ↦ glueRightSeq_eq_on_Icc hz hmatch (k + 1) hy)
      have hx_in : x ∈ Ioo (z k) (z (k + 2)) := ⟨hzk.trans_le hk.1, hk.2⟩
      exact (hpaste x (Ioo_subset_Icc_self hx_in)).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Ioo (z k) (z (k + 2)), isOpen_Ioo, hx_in,
          fun _ ⟨hy, _⟩ ↦ Ioo_subset_Icc_self hy⟩)

/-- Under knot-value matching, `glueRightSeq z P` inherits `C²` regularity on each piece interval
`[z k, z (k + 1)]`. -/
theorem contDiffOn_two_glueRightSeq_Icc {z : ℕ → ℝ} (hz : StrictMono z) {P : ℕ → ℝ → ℝ}
    (hmatch : ∀ j : ℕ, P (j + 1) (z (j + 1)) = P j (z (j + 1))) {k : ℕ}
    (hPk : ContDiffOn ℝ 2 (P k) (Icc (z k) (z (k + 1)))) :
    ContDiffOn ℝ 2 (glueRightSeq z P) (Icc (z k) (z (k + 1))) :=
  hPk.congr fun _ hx ↦ glueRightSeq_eq_on_Icc hz hmatch k hx

/-- Under knot-value matching, the first `derivWithin` of `glueRightSeq z P` on `[z k, z (k + 1)]`
equals that of `P k`. -/
theorem derivWithin_glueRightSeq_Icc {z : ℕ → ℝ} (hz : StrictMono z) {P : ℕ → ℝ → ℝ}
    (hmatch : ∀ j : ℕ, P (j + 1) (z (j + 1)) = P j (z (j + 1))) (k : ℕ) {x : ℝ}
    (hx : x ∈ Icc (z k) (z (k + 1))) :
    derivWithin (glueRightSeq z P) (Icc (z k) (z (k + 1))) x =
      derivWithin (P k) (Icc (z k) (z (k + 1))) x := by
  have heq : EqOn (glueRightSeq z P) (P k) (Icc (z k) (z (k + 1))) :=
    fun _ hy ↦ glueRightSeq_eq_on_Icc hz hmatch k hy
  exact derivWithin_congr heq (heq hx)

/-- Under knot-value matching, the second `derivWithin` of `glueRightSeq z P` on `[z k, z (k + 1)]`
equals that of `P k`. -/
theorem derivWithin_twice_glueRightSeq_Icc {z : ℕ → ℝ} (hz : StrictMono z) {P : ℕ → ℝ → ℝ}
    (hmatch : ∀ j : ℕ, P (j + 1) (z (j + 1)) = P j (z (j + 1))) (k : ℕ) {x : ℝ}
    (hx : x ∈ Icc (z k) (z (k + 1))) :
    derivWithin (derivWithin (glueRightSeq z P) (Icc (z k) (z (k + 1))))
        (Icc (z k) (z (k + 1))) x =
      derivWithin (derivWithin (P k) (Icc (z k) (z (k + 1)))) (Icc (z k) (z (k + 1))) x := by
  have heq : EqOn (derivWithin (glueRightSeq z P) (Icc (z k) (z (k + 1))))
      (derivWithin (P k) (Icc (z k) (z (k + 1)))) (Icc (z k) (z (k + 1))) :=
    fun _ hy ↦ derivWithin_glueRightSeq_Icc hz hmatch k hy
  exact derivWithin_congr heq (heq hx)

/-- When `glueRightSeq z P` is `C²` on `[z 0, ∞)`, its first `derivWithin` on `[z 0, ∞)` restricts
on `[z k, z (k + 1)]` to the piece derivative `derivWithin (P k) (Icc (z k) (z (k + 1)))`. -/
theorem derivWithin_glueRightSeq_Ici {z : ℕ → ℝ} (hz : StrictMono z)
    (htend : Tendsto z atTop atTop) {P : ℕ → ℝ → ℝ}
    (hP : ∀ j : ℕ, ContDiffOn ℝ 2 (P j) (Icc (z j) (z (j + 1))))
    (hf : ContDiffOn ℝ 2 (glueRightSeq z P) (Ici (z 0))) (k : ℕ) {x : ℝ}
    (hx : x ∈ Icc (z k) (z (k + 1))) :
    derivWithin (glueRightSeq z P) (Ici (z 0)) x =
      derivWithin (P k) (Icc (z k) (z (k + 1))) x := by
  have hmatch := (continuousOn_glueRightSeq_iff hz htend fun j ↦ (hP j).continuousOn).mp
    hf.continuousOn
  have hsub : Icc (z k) (z (k + 1)) ⊆ Ici (z 0) := fun _ hy ↦
    (hz.monotone (Nat.zero_le k)).trans hy.1
  have hd := (((hf.of_le (by norm_num)).differentiableOn one_ne_zero x (hsub hx)
    ).hasDerivWithinAt.mono hsub).derivWithin (uniqueDiffOn_Icc (hz (Nat.lt_succ_self k)) x hx)
  rw [← hd, derivWithin_glueRightSeq_Icc hz hmatch k hx]

/-- When `glueRightSeq z P` is `C²` on `[z 0, ∞)`, its second `derivWithin` on `[z 0, ∞)` restricts
on `[z k, z (k + 1)]` to the piece second derivative on `[z k, z (k + 1)]`. -/
theorem derivWithin_twice_glueRightSeq_Ici {z : ℕ → ℝ} (hz : StrictMono z)
    (htend : Tendsto z atTop atTop) {P : ℕ → ℝ → ℝ}
    (hP : ∀ j : ℕ, ContDiffOn ℝ 2 (P j) (Icc (z j) (z (j + 1))))
    (hf : ContDiffOn ℝ 2 (glueRightSeq z P) (Ici (z 0))) (k : ℕ) {x : ℝ}
    (hx : x ∈ Icc (z k) (z (k + 1))) :
    derivWithin (derivWithin (glueRightSeq z P) (Ici (z 0))) (Ici (z 0)) x =
      derivWithin (derivWithin (P k) (Icc (z k) (z (k + 1)))) (Icc (z k) (z (k + 1))) x := by
  have hsub : Icc (z k) (z (k + 1)) ⊆ Ici (z 0) := fun _ hy ↦
    (hz.monotone (Nat.zero_le k)).trans hy.1
  have hf' : ContDiffOn ℝ 1 (derivWithin (glueRightSeq z P) (Ici (z 0))) (Ici (z 0)) :=
    hf.derivWithin (uniqueDiffOn_Ici (z 0)) (m := 1) (by norm_num)
  have hd := ((hf'.differentiableOn one_ne_zero x (hsub hx)).hasDerivWithinAt.mono hsub
    ).derivWithin (uniqueDiffOn_Icc (hz (Nat.lt_succ_self k)) x hx)
  have heq : EqOn (derivWithin (glueRightSeq z P) (Ici (z 0)))
      (derivWithin (P k) (Icc (z k) (z (k + 1)))) (Icc (z k) (z (k + 1))) :=
    fun _ hy ↦ derivWithin_glueRightSeq_Ici hz htend hP hf k hy
  rw [← hd, derivWithin_congr heq (heq hx)]

/-- **Sharp `C²([z 0, ∞))` knot-matching theorem**: for `C²` pieces `P k` on `[z k, z (k + 1)]`
along a strictly increasing divergent sequence `z`, `glueRightSeq z P` belongs to `C²([z 0, ∞))`
if and only if the 0th, 1st, and 2nd `derivWithin`s of `P (k + 1)` and `P k` agree at every
interior knot `z (k + 1)`. -/
theorem contDiffOn_two_glueRightSeq_iff {z : ℕ → ℝ} (hz : StrictMono z)
    (htend : Tendsto z atTop atTop) {P : ℕ → ℝ → ℝ}
    (hP : ∀ k : ℕ, ContDiffOn ℝ 2 (P k) (Icc (z k) (z (k + 1)))) :
    ContDiffOn ℝ 2 (glueRightSeq z P) (Ici (z 0)) ↔
      ∀ k : ℕ,
        P (k + 1) (z (k + 1)) = P k (z (k + 1)) ∧
        derivWithin (P (k + 1)) (Icc (z (k + 1)) (z (k + 2))) (z (k + 1)) =
          derivWithin (P k) (Icc (z k) (z (k + 1))) (z (k + 1)) ∧
        derivWithin (derivWithin (P (k + 1)) (Icc (z (k + 1)) (z (k + 2))))
            (Icc (z (k + 1)) (z (k + 2))) (z (k + 1)) =
          derivWithin (derivWithin (P k) (Icc (z k) (z (k + 1))))
            (Icc (z k) (z (k + 1))) (z (k + 1)) := by
  constructor
  · intro hf k
    have hmatch := (continuousOn_glueRightSeq_iff hz htend fun j ↦ (hP j).continuousOn).mp
      hf.continuousOn
    have hm1 : z (k + 1) ∈ Icc (z (k + 1)) (z (k + 2)) :=
      ⟨le_rfl, (hz (Nat.lt_succ_self (k + 1))).le⟩
    have hm0 : z (k + 1) ∈ Icc (z k) (z (k + 1)) :=
      ⟨(hz (Nat.lt_succ_self k)).le, le_rfl⟩
    refine ⟨hmatch k, ?_, ?_⟩
    · rw [← derivWithin_glueRightSeq_Ici hz htend hP hf (k + 1) hm1,
        ← derivWithin_glueRightSeq_Ici hz htend hP hf k hm0]
    · rw [← derivWithin_twice_glueRightSeq_Ici hz htend hP hf (k + 1) hm1,
        ← derivWithin_twice_glueRightSeq_Ici hz htend hP hf k hm0]
  · intro hcond
    have hmatch : ∀ j : ℕ, P (j + 1) (z (j + 1)) = P j (z (j + 1)) := fun j ↦ (hcond j).1
    refine contDiffOn_of_locally_contDiffOn fun x hx ↦ ?_
    rcases lt_or_ge x (z 1) with hlt | hge
    · refine ⟨Iio (z 1), isOpen_Iio, hlt,
        (contDiffOn_two_glueRightSeq_Icc hz hmatch (hP 0)).mono fun _ ⟨hy, hy1⟩ ↦ ⟨hy, hy1.le⟩⟩
    · obtain ⟨k, hk⟩ := exists_mem_Ico_of_strictMono_tendsto hz htend hge
      have hzk : z k < z (k + 1) := hz (Nat.lt_succ_self k)
      have hzk1 : z (k + 1) < z (k + 2) := hz (Nat.lt_succ_self (k + 1))
      have hm1 : z (k + 1) ∈ Icc (z (k + 1)) (z (k + 2)) := ⟨le_rfl, hzk1.le⟩
      have hm0 : z (k + 1) ∈ Icc (z k) (z (k + 1)) := ⟨hzk.le, le_rfl⟩
      have hpaste : ContDiffOn ℝ 2 (glueRightSeq z P) (Icc (z k) (z (k + 2))) := by
        refine contDiffOn_two_Icc_paste hzk hzk1
          (contDiffOn_two_glueRightSeq_Icc hz hmatch (hP k))
          (contDiffOn_two_glueRightSeq_Icc hz hmatch (hP (k + 1))) ?_ ?_
        · rw [derivWithin_glueRightSeq_Icc hz hmatch (k + 1) hm1,
            derivWithin_glueRightSeq_Icc hz hmatch k hm0, (hcond k).2.1]
        · rw [derivWithin_twice_glueRightSeq_Icc hz hmatch (k + 1) hm1,
            derivWithin_twice_glueRightSeq_Icc hz hmatch k hm0, (hcond k).2.2]
      exact ⟨Ioo (z k) (z (k + 2)), isOpen_Ioo, ⟨hzk.trans_le hk.1, hk.2⟩,
        hpaste.mono fun _ ⟨_, hy⟩ ↦ Ioo_subset_Icc_self hy⟩

end GlueRightSeq

/-! ### 3. Countable Gluing on the Left Half-Line `(-∞, w 0]` -/

section GlueLeftSeq

/-- Countable piecewise gluing on `(-∞, w 0]` along a decreasing knot sequence `w : ℕ → ℝ`,
defined by reflection `x ↦ -x` from `Papers.arxiv_2507_08859.glueRightSeq`. -/
noncomputable def glueLeftSeq (w : ℕ → ℝ) (G : ℕ → ℝ → ℝ) (x : ℝ) : ℝ :=
  glueRightSeq (fun k ↦ -w k) (fun k y ↦ G k (-y)) (-x)

/-- Definitional unfolding of `Papers.arxiv_2507_08859.glueLeftSeq`. -/
theorem glueLeftSeq_def (w : ℕ → ℝ) (G : ℕ → ℝ → ℝ) (x : ℝ) :
    glueLeftSeq w G x = glueRightSeq (fun k ↦ -w k) (fun k y ↦ G k (-y)) (-x) := rfl

private lemma strictMono_neg_of_strictAnti {w : ℕ → ℝ} (hw : StrictAnti w) :
    StrictMono (fun k ↦ -w k) :=
  fun _ _ hij ↦ neg_lt_neg (hw hij)

private lemma tendsto_neg_atTop_of_atBot {w : ℕ → ℝ} (htend : Tendsto w atTop atBot) :
    Tendsto (fun k ↦ -w k) atTop atTop :=
  tendsto_atTop.mpr fun B ↦ (tendsto_atBot.mp htend (-B)).mono fun _ hk ↦ le_neg.mp hk

/-- For `w 1 ≤ x`, `glueLeftSeq w G x` evaluates to the initial piece `G 0 x`. -/
theorem glueLeftSeq_eq_zero_piece {w : ℕ → ℝ} {G : ℕ → ℝ → ℝ} {x : ℝ} (hx : w 1 ≤ x) :
    glueLeftSeq w G x = G 0 x := by
  rw [glueLeftSeq_def, glueRightSeq_eq_zero_piece (neg_le_neg hx), neg_neg]

/-- On `[w 1, w 0]`, `glueLeftSeq w G` agrees with `G 0`. -/
theorem glueLeftSeq_eq_on_Icc_zero {w : ℕ → ℝ} {G : ℕ → ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Icc (w 1) (w 0)) :
    glueLeftSeq w G x = G 0 x :=
  glueLeftSeq_eq_zero_piece hx.1

/-- On `[w (k + 1), w k)` (`StrictAnti w`), `glueLeftSeq w G` evaluates to `G k`. -/
theorem glueLeftSeq_eq_on_Ico {w : ℕ → ℝ} (hw : StrictAnti w) (G : ℕ → ℝ → ℝ) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ico (w (k + 1)) (w k)) :
    glueLeftSeq w G x = G k x := by
  rw [glueLeftSeq_def, glueRightSeq_eq_on_Ioc (strictMono_neg_of_strictAnti hw) _ k
    ⟨neg_lt_neg hx.2, neg_le_neg hx.1⟩, neg_neg]

/-- On `(w (k + 1), w k)` (`StrictAnti w`), `glueLeftSeq w G` evaluates to `G k`. -/
theorem glueLeftSeq_eq_on_Ioo {w : ℕ → ℝ} (hw : StrictAnti w) (G : ℕ → ℝ → ℝ) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (w (k + 1)) (w k)) :
    glueLeftSeq w G x = G k x :=
  glueLeftSeq_eq_on_Ico hw G k (Ioo_subset_Ico_self hx)

/-- When adjacent pieces agree at every interior knot `w (j + 1)`, `glueLeftSeq w G` agrees with
`G k` on the full closed interval `[w (k + 1), w k]`. -/
theorem glueLeftSeq_eq_on_Icc {w : ℕ → ℝ} (hw : StrictAnti w) {G : ℕ → ℝ → ℝ}
    (hmatch : ∀ j : ℕ, G (j + 1) (w (j + 1)) = G j (w (j + 1))) (k : ℕ) {x : ℝ}
    (hx : x ∈ Icc (w (k + 1)) (w k)) :
    glueLeftSeq w G x = G k x := by
  have hm : ∀ j : ℕ, G (j + 1) (- -w (j + 1)) = G j (- -w (j + 1)) := by
    intro j; simpa using hmatch j
  rw [glueLeftSeq_def, glueRightSeq_eq_on_Icc (strictMono_neg_of_strictAnti hw) hm k
    ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩, neg_neg]

@[simp]
theorem glueLeftSeq_add_const (w : ℕ → ℝ) (G : ℕ → ℝ → ℝ) (c x : ℝ) :
    glueLeftSeq w (fun k y ↦ G k y + c) x = glueLeftSeq w G x + c :=
  glueRightSeq_add_const _ _ c (-x)

@[simp]
theorem glueLeftSeq_sub_const (w : ℕ → ℝ) (G : ℕ → ℝ → ℝ) (c x : ℝ) :
    glueLeftSeq w (fun k y ↦ G k y - c) x = glueLeftSeq w G x - c :=
  glueRightSeq_sub_const _ _ c (-x)

private lemma derivWithin_comp_neg_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) {y : ℝ} (hy : y ∈ Icc (-b) (-a)) :
    derivWithin (fun u ↦ f (-u)) (Icc (-b) (-a)) y = -derivWithin f (Icc a b) (-y) := by
  have hny : -y ∈ Icc a b := ⟨le_neg.mp hy.2, neg_le.mp hy.1⟩
  have hdf := (hf.differentiableOn one_ne_zero (-y) hny).hasDerivWithinAt
  have hneg : HasDerivWithinAt (fun u : ℝ ↦ -u) (-1) (Icc (-b) (-a)) y :=
    (hasDerivAt_id y).neg.hasDerivWithinAt
  have hcomp := ((hdf.hasFDerivWithinAt.comp y hneg.hasFDerivWithinAt
    fun _ hu ↦ ⟨le_neg.mp hu.2, neg_le.mp hu.1⟩).hasDerivWithinAt).congr (fun _ _ ↦ rfl) rfl
  exact (hcomp.derivWithin (uniqueDiffOn_Icc (neg_lt_neg hab) y hy)).trans (by simp)

private lemma derivWithin_twice_comp_neg_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) {y : ℝ} (hy : y ∈ Icc (-b) (-a)) :
    derivWithin (derivWithin (fun u ↦ f (-u)) (Icc (-b) (-a))) (Icc (-b) (-a)) y =
      derivWithin (derivWithin f (Icc a b)) (Icc a b) (-y) := by
  have heq : EqOn (derivWithin (fun u ↦ f (-u)) (Icc (-b) (-a)))
      (fun u ↦ -derivWithin f (Icc a b) (-u)) (Icc (-b) (-a)) :=
    fun _ hu ↦ derivWithin_comp_neg_Icc hab (hf.of_le (by norm_num)) hu
  have hf' : ContDiffOn ℝ 1 (derivWithin f (Icc a b)) (Icc a b) :=
    hf.derivWithin (uniqueDiffOn_Icc hab) (m := 1) (by norm_num)
  have hneg_eq :
      (fun u ↦ -derivWithin f (Icc a b) (-u)) = -(fun u ↦ derivWithin f (Icc a b) (-u)) := rfl
  rw [derivWithin_congr heq (heq hy), hneg_eq, derivWithin.neg,
    derivWithin_comp_neg_Icc hab hf' hy, neg_neg]

/-- **Necessary and sufficient `C⁰((-∞, w 0])` knot-matching criterion**: for continuous pieces
`G k` on `[w (k + 1), w k]` along a strictly decreasing sequence `w → -∞`, `glueLeftSeq w G` is
continuous on `(-∞, w 0]` if and only if adjacent pieces agree at every interior knot
`w (k + 1)`. -/
theorem continuousOn_glueLeftSeq_iff {w : ℕ → ℝ} (hw : StrictAnti w)
    (htend : Tendsto w atTop atBot) {G : ℕ → ℝ → ℝ}
    (hG : ∀ k : ℕ, ContinuousOn (G k) (Icc (w (k + 1)) (w k))) :
    ContinuousOn (glueLeftSeq w G) (Iic (w 0)) ↔
      ∀ k : ℕ, G (k + 1) (w (k + 1)) = G k (w (k + 1)) := by
  have hP : ∀ k : ℕ, ContinuousOn (fun y ↦ G k (-y)) (Icc (-w k) (-w (k + 1))) := fun k ↦
    (hG k).comp continuous_neg.continuousOn fun _ hy ↦ ⟨le_neg.mp hy.2, neg_le.mp hy.1⟩
  have hiff : ContinuousOn (glueLeftSeq w G) (Iic (w 0)) ↔
      ContinuousOn (glueRightSeq (fun k ↦ -w k) (fun k y ↦ G k (-y))) (Ici (-w 0)) := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.comp continuous_neg.continuousOn fun _ hx ↦ neg_le_neg hx⟩
    exact (h.comp continuous_neg.continuousOn fun _ hy ↦ neg_le.mp hy).congr
      fun y _ ↦ by simp [glueLeftSeq_def]
  rw [hiff, continuousOn_glueRightSeq_iff (strictMono_neg_of_strictAnti hw)
    (tendsto_neg_atTop_of_atBot htend) hP]
  simp only [neg_neg]

/-- Under knot-value matching, `glueLeftSeq w G` inherits `C²` regularity on each piece interval
`[w (k + 1), w k]`. -/
theorem contDiffOn_two_glueLeftSeq_Icc {w : ℕ → ℝ} (hw : StrictAnti w) {G : ℕ → ℝ → ℝ}
    (hmatch : ∀ j : ℕ, G (j + 1) (w (j + 1)) = G j (w (j + 1))) {k : ℕ}
    (hGk : ContDiffOn ℝ 2 (G k) (Icc (w (k + 1)) (w k))) :
    ContDiffOn ℝ 2 (glueLeftSeq w G) (Icc (w (k + 1)) (w k)) :=
  hGk.congr fun _ hx ↦ glueLeftSeq_eq_on_Icc hw hmatch k hx

/-- Under knot-value matching, the first `derivWithin` of `glueLeftSeq w G` on `[w (k + 1), w k]`
equals that of `G k`. -/
theorem derivWithin_glueLeftSeq_Icc {w : ℕ → ℝ} (hw : StrictAnti w) {G : ℕ → ℝ → ℝ}
    (hmatch : ∀ j : ℕ, G (j + 1) (w (j + 1)) = G j (w (j + 1))) (k : ℕ) {x : ℝ}
    (hx : x ∈ Icc (w (k + 1)) (w k)) :
    derivWithin (glueLeftSeq w G) (Icc (w (k + 1)) (w k)) x =
      derivWithin (G k) (Icc (w (k + 1)) (w k)) x := by
  have heq : EqOn (glueLeftSeq w G) (G k) (Icc (w (k + 1)) (w k)) :=
    fun _ hy ↦ glueLeftSeq_eq_on_Icc hw hmatch k hy
  exact derivWithin_congr heq (heq hx)

/-- Under knot-value matching, the second `derivWithin` of `glueLeftSeq w G` on `[w (k + 1), w k]`
equals that of `G k`. -/
theorem derivWithin_twice_glueLeftSeq_Icc {w : ℕ → ℝ} (hw : StrictAnti w) {G : ℕ → ℝ → ℝ}
    (hmatch : ∀ j : ℕ, G (j + 1) (w (j + 1)) = G j (w (j + 1))) (k : ℕ) {x : ℝ}
    (hx : x ∈ Icc (w (k + 1)) (w k)) :
    derivWithin (derivWithin (glueLeftSeq w G) (Icc (w (k + 1)) (w k)))
        (Icc (w (k + 1)) (w k)) x =
      derivWithin (derivWithin (G k) (Icc (w (k + 1)) (w k))) (Icc (w (k + 1)) (w k)) x := by
  have heq : EqOn (derivWithin (glueLeftSeq w G) (Icc (w (k + 1)) (w k)))
      (derivWithin (G k) (Icc (w (k + 1)) (w k))) (Icc (w (k + 1)) (w k)) :=
    fun _ hy ↦ derivWithin_glueLeftSeq_Icc hw hmatch k hy
  exact derivWithin_congr heq (heq hx)

/-- When `glueLeftSeq w G` is `C²` on `(-∞, w 0]`, its first `derivWithin` on `(-∞, w 0]` restricts
on `[w (k + 1), w k]` to the piece derivative `derivWithin (G k) (Icc (w (k + 1)) (w k))`. -/
theorem derivWithin_glueLeftSeq_Iic {w : ℕ → ℝ} (hw : StrictAnti w)
    (htend : Tendsto w atTop atBot) {G : ℕ → ℝ → ℝ}
    (hG : ∀ j : ℕ, ContDiffOn ℝ 2 (G j) (Icc (w (j + 1)) (w j)))
    (hf : ContDiffOn ℝ 2 (glueLeftSeq w G) (Iic (w 0))) (k : ℕ) {x : ℝ}
    (hx : x ∈ Icc (w (k + 1)) (w k)) :
    derivWithin (glueLeftSeq w G) (Iic (w 0)) x =
      derivWithin (G k) (Icc (w (k + 1)) (w k)) x := by
  have hmatch := (continuousOn_glueLeftSeq_iff hw htend fun j ↦ (hG j).continuousOn).mp
    hf.continuousOn
  have hsub : Icc (w (k + 1)) (w k) ⊆ Iic (w 0) := fun _ hy ↦
    hy.2.trans (hw.antitone (Nat.zero_le k))
  have hd := (((hf.of_le (by norm_num)).differentiableOn one_ne_zero x (hsub hx)
    ).hasDerivWithinAt.mono hsub).derivWithin (uniqueDiffOn_Icc (hw (Nat.lt_succ_self k)) x hx)
  rw [← hd, derivWithin_glueLeftSeq_Icc hw hmatch k hx]

/-- When `glueLeftSeq w G` is `C²` on `(-∞, w 0]`, its second `derivWithin` on `(-∞, w 0]` restricts
on `[w (k + 1), w k]` to the piece second derivative on `[w (k + 1), w k]`. -/
theorem derivWithin_twice_glueLeftSeq_Iic {w : ℕ → ℝ} (hw : StrictAnti w)
    (htend : Tendsto w atTop atBot) {G : ℕ → ℝ → ℝ}
    (hG : ∀ j : ℕ, ContDiffOn ℝ 2 (G j) (Icc (w (j + 1)) (w j)))
    (hf : ContDiffOn ℝ 2 (glueLeftSeq w G) (Iic (w 0))) (k : ℕ) {x : ℝ}
    (hx : x ∈ Icc (w (k + 1)) (w k)) :
    derivWithin (derivWithin (glueLeftSeq w G) (Iic (w 0))) (Iic (w 0)) x =
      derivWithin (derivWithin (G k) (Icc (w (k + 1)) (w k))) (Icc (w (k + 1)) (w k)) x := by
  have hsub : Icc (w (k + 1)) (w k) ⊆ Iic (w 0) := fun _ hy ↦
    hy.2.trans (hw.antitone (Nat.zero_le k))
  have hf' : ContDiffOn ℝ 1 (derivWithin (glueLeftSeq w G) (Iic (w 0))) (Iic (w 0)) :=
    hf.derivWithin (uniqueDiffOn_Iic (w 0)) (m := 1) (by norm_num)
  have hd := ((hf'.differentiableOn one_ne_zero x (hsub hx)).hasDerivWithinAt.mono hsub
    ).derivWithin (uniqueDiffOn_Icc (hw (Nat.lt_succ_self k)) x hx)
  have heq : EqOn (derivWithin (glueLeftSeq w G) (Iic (w 0)))
      (derivWithin (G k) (Icc (w (k + 1)) (w k))) (Icc (w (k + 1)) (w k)) :=
    fun _ hy ↦ derivWithin_glueLeftSeq_Iic hw htend hG hf k hy
  rw [← hd, derivWithin_congr heq (heq hx)]

/-- **Sharp `C²((-∞, w 0])` knot-matching theorem**: for `C²` pieces `G k` on `[w (k + 1), w k]`
along a strictly decreasing sequence `w → -∞`, `glueLeftSeq w G` belongs to `C²((-∞, w 0])` if and
only if the 0th, 1st, and 2nd `derivWithin`s of `G (k + 1)` and `G k` agree at every interior knot
`w (k + 1)`. -/
theorem contDiffOn_two_glueLeftSeq_iff {w : ℕ → ℝ} (hw : StrictAnti w)
    (htend : Tendsto w atTop atBot) {G : ℕ → ℝ → ℝ}
    (hG : ∀ k : ℕ, ContDiffOn ℝ 2 (G k) (Icc (w (k + 1)) (w k))) :
    ContDiffOn ℝ 2 (glueLeftSeq w G) (Iic (w 0)) ↔
      ∀ k : ℕ,
        G (k + 1) (w (k + 1)) = G k (w (k + 1)) ∧
        derivWithin (G (k + 1)) (Icc (w (k + 2)) (w (k + 1))) (w (k + 1)) =
          derivWithin (G k) (Icc (w (k + 1)) (w k)) (w (k + 1)) ∧
        derivWithin (derivWithin (G (k + 1)) (Icc (w (k + 2)) (w (k + 1))))
            (Icc (w (k + 2)) (w (k + 1))) (w (k + 1)) =
          derivWithin (derivWithin (G k) (Icc (w (k + 1)) (w k)))
            (Icc (w (k + 1)) (w k)) (w (k + 1)) := by
  have hc_neg : ContDiffOn ℝ 2 (fun y : ℝ ↦ -y) univ :=
    ((-ContinuousLinearMap.id ℝ ℝ).contDiff (n := 2)).contDiffOn.congr fun _ _ ↦ rfl
  have hP : ∀ k : ℕ, ContDiffOn ℝ 2 (fun y ↦ G k (-y)) (Icc (-w k) (-w (k + 1))) := fun k ↦
    (hG k).comp (hc_neg.mono (subset_univ _)) fun _ hy ↦ ⟨le_neg.mp hy.2, neg_le.mp hy.1⟩
  have hiff : ContDiffOn ℝ 2 (glueLeftSeq w G) (Iic (w 0)) ↔
      ContDiffOn ℝ 2 (glueRightSeq (fun k ↦ -w k) (fun k y ↦ G k (-y))) (Ici (-w 0)) := by
    refine ⟨fun h ↦ ?_, fun h ↦
      h.comp (hc_neg.mono (subset_univ _)) fun _ hx ↦ neg_le_neg hx⟩
    exact (h.comp (hc_neg.mono (subset_univ _)) fun _ hy ↦ neg_le.mp hy).congr
      fun y _ ↦ by simp [glueLeftSeq_def]
  rw [hiff, contDiffOn_two_glueRightSeq_iff (strictMono_neg_of_strictAnti hw)
    (tendsto_neg_atTop_of_atBot htend) hP]
  refine forall_congr' fun k ↦ ?_
  have hwk : w (k + 1) < w k := hw (Nat.lt_succ_self k)
  have hwk1 : w (k + 2) < w (k + 1) := hw (Nat.lt_succ_self (k + 1))
  have hm0 : -w (k + 1) ∈ Icc (-w k) (-w (k + 1)) := ⟨neg_le_neg hwk.le, le_rfl⟩
  have hm1 : -w (k + 1) ∈ Icc (-w (k + 1)) (-w (k + 2)) := ⟨le_rfl, neg_le_neg hwk1.le⟩
  rw [derivWithin_comp_neg_Icc hwk1 ((hG (k + 1)).of_le (by norm_num)) hm1,
    derivWithin_comp_neg_Icc hwk ((hG k).of_le (by norm_num)) hm0,
    derivWithin_twice_comp_neg_Icc hwk1 (hG (k + 1)) hm1,
    derivWithin_twice_comp_neg_Icc hwk (hG k) hm0, neg_neg, neg_inj]

end GlueLeftSeq

end Papers.arxiv_2507_08859
