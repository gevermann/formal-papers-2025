

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter Tóth, "Measurable solutions of an
   alternative functional equation", arXiv:2508.17118 (v1), https://arxiv.org/abs/2508.17118v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17118.MeasurableLocal

/-!
# Alternative Functional Equation: Classification of Measurable Solutions

Complete classification of measurable solutions `(φ, ψ₁, ψ₂)` to the alternative functional equation
$$\varphi\!\left(\frac{x + y}{2}\right)(\psi_1(x) - \psi_2(y)) = 0 \qquad (x \in I_1,\, y \in I_2)$$
on nonempty open intervals `I₁, I₂ : Set ℝ` (`Real.IsOpenInterval`), from Section 3 of Péter Tóth's
paper *Measurable solutions of an alternative functional equation* (`arXiv:2508.17118v1`).

Assuming only that `φ` is `volume.restrict (midpointSet I₁ I₂)`-null-measurable, every solution
falls into one of three mutually exclusive regimes:
1. `MeasurableCase1`: `φ` vanishes almost everywhere on `midpointSet I₁ I₂`, or `ψ₁` on `I₁` and
   `ψ₂` on `I₂` are equal to a single common constant.
2. `MeasurableCase2Strict` (refining `MeasurableCase2`): `φ` has positive-measure support on
   `midpointSet I₁ I₂`, neither `ψ₁` nor `ψ₂` is constant, and `ψ₁, ψ₂` share a common constant `l`
   on open left-end subintervals `U₁, U₂` and/or a common constant `ν` on open right-end
   subintervals `V₁, V₂`, while `φ` vanishes almost everywhere on midpoints involving the nonempty
   interior-closed complements `Kᵢ = Iᵢ \ (Uᵢ ∪ Vᵢ)`.
3. `MeasurableCase3Strict` (refining `MeasurableCase3`, `Case3OnIndexed`, and
   `MeasurableCase3IndexedStrict`): `φ` has positive-measure support on `midpointSet I₁ I₂`, one
   of `ψ₁, ψ₂` equals a constant `l` on its entire domain while the other is non-constant and
   equals `l` on a proper countable pairwise-disjoint union of nonempty open subintervals, off whose
   midpoints `φ` vanishes identically.

## Main declarations

* `Papers.arxiv_2508_17118.measurableCase1_disjoint_measurableCase2Strict`,
  `Papers.arxiv_2508_17118.measurableCase1_disjoint_measurableCase3Strict`,
  `Papers.arxiv_2508_17118.measurableCase2Strict_disjoint_measurableCase3Strict`,
  `Papers.arxiv_2508_17118.measurableCase1_disjoint_measurableCase3IndexedStrict`,
  `Papers.arxiv_2508_17118.measurableCase2Strict_disjoint_measurableCase3IndexedStrict`: pairwise
  mutual exclusivity of `MeasurableCase1`, `MeasurableCase2Strict`, and `MeasurableCase3Strict` (as
  well as `MeasurableCase3IndexedStrict`).
* `Papers.arxiv_2508_17118.thm_main_measurable_exclusive`,
  `Papers.arxiv_2508_17118.thm_main_measurable_indexed_exclusive`,
  `Papers.arxiv_2508_17118.thm_main_measurable_unique`: sharp mutually exclusive three-way
  classifications (`MeasurableCase1`, `MeasurableCase2Strict`, or `MeasurableCase3Strict` /
  `MeasurableCase3IndexedStrict`) for null-measurable solutions on nonempty open intervals.
* `Papers.arxiv_2508_17118.thm_main_measurable`: verbatim three-case disjunction
  (`MeasurableCase1`, `MeasurableCase2`, or `MeasurableCase3`) for null-measurable solutions on
  nonempty open intervals.
* `Papers.arxiv_2508_17118.thm_main_measurable_indexed`: indexed-family formulation replacing
  `MeasurableCase3` with `Case3OnIndexed I₂ I₁ φ ψ₂ ψ₁ ∨ Case3OnIndexed I₁ I₂ φ ψ₁ ψ₂`.

## Source correspondence

From `P-Toth_Measurable_solutions_of_an_alternative_func_eq.tex`:
* `\label{thm-main_measurable}`: `Papers.arxiv_2508_17118.thm_main_measurable_exclusive`,
  `Papers.arxiv_2508_17118.thm_main_measurable_indexed_exclusive`,
  `Papers.arxiv_2508_17118.thm_main_measurable_unique`,
  `Papers.arxiv_2508_17118.thm_main_measurable`,
  `Papers.arxiv_2508_17118.thm_main_measurable_indexed`,
  `Papers.arxiv_2508_17118.measurableCase1_disjoint_measurableCase2Strict`,
  `Papers.arxiv_2508_17118.measurableCase1_disjoint_measurableCase3Strict`,
  `Papers.arxiv_2508_17118.measurableCase2Strict_disjoint_measurableCase3Strict`,
  `Papers.arxiv_2508_17118.measurableCase1_disjoint_measurableCase3IndexedStrict`,
  `Papers.arxiv_2508_17118.measurableCase2Strict_disjoint_measurableCase3IndexedStrict`.

## Formalization notes

* In `\label{thm-main_measurable}`, the claim that "exactly one" of the three unmodified cases holds
  does not hold literally because `MeasurableCase1`, `MeasurableCase2`, and `MeasurableCase3`
  overlap on constant or partially constant solutions (`thm_main_all_cases_overlap` and
  `thm_main_case2_case3_overlap_not_case1`). `thm_main_measurable` and `thm_main_measurable_indexed`
  prove the unmodified disjunctions, while `thm_main_measurable_exclusive`,
  `thm_main_measurable_indexed_exclusive`, `thm_main_measurable_unique`, and the `*_disjoint_*`
  theorems establish existence and pairwise mutual exclusivity for the strict predicates.
* In the proof of the second case of `\label{thm-main_measurable}`, `U_1, U_2` (and similarly
  `V_1, V_2`) are defined independently for `i = 1, 2` whenever `A_i(\lambda)` is nonempty for some
  `\lambda`. If `A_1(\lambda_1)` and `A_2(\lambda_2)` are nonempty for distinct constants
  `\lambda_1 \neq \lambda_2` (or for only one index `i`), `U_1` and `U_2` do not share a single
  constant `\lambda`. Defining `U_1, U_2` jointly when `A_1(\lambda)` and `A_2(\lambda)` are both
  nonempty for a common `\lambda` (and setting `U_1 = U_2 = \emptyset` otherwise), and symmetrically
  for `V_1, V_2`, yields the stated common constants.
-/

@[expose] public section

namespace Papers.arxiv_2508_17118

open MeasureTheory Real Set

/-! ### 1. Pairwise Mutual Exclusivity of the Strict Classification Cases -/

/-- `MeasurableCase1` and `MeasurableCase2Strict` are mutually exclusive on any sets
`I₁, I₂ : Set ℝ`. -/
theorem measurableCase1_disjoint_measurableCase2Strict {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ}
    (h1 : MeasurableCase1 I₁ I₂ φ ψ₁ ψ₂) : ¬ MeasurableCase2Strict I₁ I₂ φ ψ₁ ψ₂ := by
  intro h2
  rcases measurableCase2Strict_iff.mp h2 with ⟨_, hpos, hnc₁, _⟩
  rcases measurableCase1_iff.mp h1 with hvol0 | ⟨l, hψ₁, _⟩
  · exact hpos.ne' hvol0
  · exact hnc₁ (constOn_iff.mpr ⟨l, hψ₁⟩)

/-- `MeasurableCase1` and `MeasurableCase3Strict` are mutually exclusive on any sets
`I₁, I₂ : Set ℝ`. -/
theorem measurableCase1_disjoint_measurableCase3Strict {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ}
    (h1 : MeasurableCase1 I₁ I₂ φ ψ₁ ψ₂) : ¬ MeasurableCase3Strict I₁ I₂ φ ψ₁ ψ₂ := by
  intro h3
  rcases measurableCase3Strict_iff.mp h3 with hc3 | hc3
  · rcases case3OnStrict_iff.mp hc3 with ⟨_, hpos, hnc₂⟩
    rw [midpointSet_comm] at hpos
    rcases measurableCase1_iff.mp h1 with hvol0 | ⟨l, _, hψ₂⟩
    · exact hpos.ne' hvol0
    · exact hnc₂ (constOn_iff.mpr ⟨l, hψ₂⟩)
  · rcases case3OnStrict_iff.mp hc3 with ⟨_, hpos, hnc₁⟩
    rcases measurableCase1_iff.mp h1 with hvol0 | ⟨l, hψ₁, _⟩
    · exact hpos.ne' hvol0
    · exact hnc₁ (constOn_iff.mpr ⟨l, hψ₁⟩)

/-- `MeasurableCase2Strict` and `MeasurableCase3Strict` are mutually exclusive on any sets
`I₁, I₂ : Set ℝ`. -/
theorem measurableCase2Strict_disjoint_measurableCase3Strict {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ}
    (h2 : MeasurableCase2Strict I₁ I₂ φ ψ₁ ψ₂) : ¬ MeasurableCase3Strict I₁ I₂ φ ψ₁ ψ₂ := by
  intro h3
  rcases measurableCase2Strict_iff.mp h2 with ⟨_, _, hnc₁, hnc₂⟩
  rcases measurableCase3Strict_iff.mp h3 with hc3 | hc3
  · rcases case3On_iff.mp (case3OnStrict_iff.mp hc3).1 with ⟨l, hψ₁, _⟩
    exact hnc₁ (constOn_iff.mpr ⟨l, hψ₁⟩)
  · rcases case3On_iff.mp (case3OnStrict_iff.mp hc3).1 with ⟨l, hψ₂, _⟩
    exact hnc₂ (constOn_iff.mpr ⟨l, hψ₂⟩)

/-- `MeasurableCase1` and `MeasurableCase3IndexedStrict` are mutually exclusive on any sets
`I₁, I₂ : Set ℝ`. -/
theorem measurableCase1_disjoint_measurableCase3IndexedStrict {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ}
    (h1 : MeasurableCase1 I₁ I₂ φ ψ₁ ψ₂) : ¬ MeasurableCase3IndexedStrict I₁ I₂ φ ψ₁ ψ₂ := by
  intro h3
  refine measurableCase1_disjoint_measurableCase3Strict h1 (measurableCase3Strict_iff.mpr ?_)
  rcases measurableCase3IndexedStrict_iff.mp h3 with hc3 | hc3
  · rcases case3OnIndexedStrict_iff.mp hc3 with ⟨hidx, hpos, hnc₂⟩
    exact Or.inl (case3OnStrict_iff.mpr ⟨hidx.to_case3On, hpos, hnc₂⟩)
  · rcases case3OnIndexedStrict_iff.mp hc3 with ⟨hidx, hpos, hnc₁⟩
    exact Or.inr (case3OnStrict_iff.mpr ⟨hidx.to_case3On, hpos, hnc₁⟩)

/-- `MeasurableCase2Strict` and `MeasurableCase3IndexedStrict` are mutually exclusive on any sets
`I₁, I₂ : Set ℝ`. -/
theorem measurableCase2Strict_disjoint_measurableCase3IndexedStrict {I₁ I₂ : Set ℝ}
    {φ ψ₁ ψ₂ : ℝ → ℝ} (h2 : MeasurableCase2Strict I₁ I₂ φ ψ₁ ψ₂) :
    ¬ MeasurableCase3IndexedStrict I₁ I₂ φ ψ₁ ψ₂ := by
  intro h3
  refine measurableCase2Strict_disjoint_measurableCase3Strict h2 (measurableCase3Strict_iff.mpr ?_)
  rcases measurableCase3IndexedStrict_iff.mp h3 with hc3 | hc3
  · rcases case3OnIndexedStrict_iff.mp hc3 with ⟨hidx, hpos, hnc₂⟩
    exact Or.inl (case3OnStrict_iff.mpr ⟨hidx.to_case3On, hpos, hnc₂⟩)
  · rcases case3OnIndexedStrict_iff.mp hc3 with ⟨hidx, hpos, hnc₁⟩
    exact Or.inr (case3OnStrict_iff.mpr ⟨hidx.to_case3On, hpos, hnc₁⟩)

/-! ### 2. End-Constancy Sets and Interior-Closed Complement Geometry (Case 2) -/

private def leftConstEnds (I : Set ℝ) (ψ : ℝ → ℝ) (l : ℝ) : Set ℝ :=
  {t ∈ I | ∀ z ∈ eIoo (eInf I) (t : EReal), ψ z = l}

private def rightConstEnds (I : Set ℝ) (ψ : ℝ → ℝ) (ν : ℝ) : Set ℝ :=
  {t ∈ I | ∀ z ∈ eIoo (t : EReal) (eSup I), ψ z = ν}

private lemma leftConstEnds_unique {I : Set ℝ} (hI : IsOpenInterval I) {ψ : ℝ → ℝ} {l₁ l₂ : ℝ}
    (h₁ : (leftConstEnds I ψ l₁).Nonempty) (h₂ : (leftConstEnds I ψ l₂).Nonempty) : l₁ = l₂ := by
  obtain ⟨t₁, ht₁I, ht₁⟩ := h₁
  obtain ⟨t₂, ht₂I, ht₂⟩ := h₂
  have hminI : min t₁ t₂ ∈ I := by
    rcases min_choice t₁ t₂ with h | h <;> simp only [h, ht₁I, ht₂I]
  obtain ⟨z, hz⟩ := eIoo_nonempty_iff.mpr (eInf_lt_coe_of_mem_isOpen hI.isOpen hminI)
  have hz₁ : z ∈ eIoo (eInf I) (t₁ : EReal) :=
    ⟨hz.1, hz.2.trans_le (EReal.coe_le_coe_iff.mpr (min_le_left t₁ t₂))⟩
  have hz₂ : z ∈ eIoo (eInf I) (t₂ : EReal) :=
    ⟨hz.1, hz.2.trans_le (EReal.coe_le_coe_iff.mpr (min_le_right t₁ t₂))⟩
  exact (ht₁ z hz₁).symm.trans (ht₂ z hz₂)

private lemma rightConstEnds_unique {I : Set ℝ} (hI : IsOpenInterval I) {ψ : ℝ → ℝ} {ν₁ ν₂ : ℝ}
    (h₁ : (rightConstEnds I ψ ν₁).Nonempty) (h₂ : (rightConstEnds I ψ ν₂).Nonempty) :
    ν₁ = ν₂ := by
  obtain ⟨t₁, ht₁I, ht₁⟩ := h₁
  obtain ⟨t₂, ht₂I, ht₂⟩ := h₂
  have hmaxI : max t₁ t₂ ∈ I := by
    rcases max_choice t₁ t₂ with h | h <;> simp only [h, ht₁I, ht₂I]
  obtain ⟨z, hz⟩ := eIoo_nonempty_iff.mpr (coe_lt_eSup_of_mem_isOpen hI.isOpen hmaxI)
  have hz₁ : z ∈ eIoo (t₁ : EReal) (eSup I) :=
    ⟨(EReal.coe_le_coe_iff.mpr (le_max_left t₁ t₂)).trans_lt hz.1, hz.2⟩
  have hz₂ : z ∈ eIoo (t₂ : EReal) (eSup I) :=
    ⟨(EReal.coe_le_coe_iff.mpr (le_max_right t₁ t₂)).trans_lt hz.1, hz.2⟩
  exact (ht₁ z hz₁).symm.trans (ht₂ z hz₂)

private lemma exists_mem_leftConstEnds_of_openInterval {I P : Set ℝ} (hP : IsOpenInterval P)
    (hPI : P ⊆ I) {γ : ℝ} (hγ : γ ∈ P) (heInf : eInf P = eInf I) {ψ : ℝ → ℝ} {l : ℝ}
    (hψ : ∀ x ∈ P, ψ x = l) : ∃ t ∈ leftConstEnds I ψ l, γ < t := by
  have hlt : (γ : EReal) < eSup P := coe_lt_eSup_of_mem_isOpen hP.isOpen hγ
  rw [eSup_def, lt_sSup_iff] at hlt
  obtain ⟨_, ⟨t, htP, rfl⟩, hγt⟩ := hlt
  refine ⟨t, ⟨hPI htP, fun z hz ↦ hψ z ?_⟩, EReal.coe_lt_coe_iff.mp hγt⟩
  rw [hP.eq_eIoo, mem_eIoo, heInf]
  exact ⟨hz.1, hz.2.trans (coe_lt_eSup_of_mem_isOpen hP.isOpen htP)⟩

private lemma exists_mem_rightConstEnds_of_openInterval {I Q : Set ℝ} (hQ : IsOpenInterval Q)
    (hQI : Q ⊆ I) {γ : ℝ} (hγ : γ ∈ Q) (heSup : eSup Q = eSup I) {ψ : ℝ → ℝ} {ν : ℝ}
    (hψ : ∀ x ∈ Q, ψ x = ν) : ∃ t ∈ rightConstEnds I ψ ν, t < γ := by
  have hlt : eInf Q < (γ : EReal) := eInf_lt_coe_of_mem_isOpen hQ.isOpen hγ
  rw [eInf_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨t, htQ, rfl⟩, htγ⟩ := hlt
  refine ⟨t, ⟨hQI htQ, fun z hz ↦ hψ z ?_⟩, EReal.coe_lt_coe_iff.mp htγ⟩
  rw [hQ.eq_eIoo, mem_eIoo, heSup]
  exact ⟨(eInf_lt_coe_of_mem_isOpen hQ.isOpen htQ).trans hz.1, hz.2⟩

private lemma leftConstEnds_props {I : Set ℝ} (hI : IsOpenInterval I) {ψ : ℝ → ℝ}
    (hnc : ¬ ConstOn ψ I) {l : ℝ} (hne : (leftConstEnds I ψ l).Nonempty) :
    eInf I < eSup (leftConstEnds I ψ l) ∧ eSup (leftConstEnds I ψ l) < eSup I ∧
      ∀ z ∈ eIoo (eInf I) (eSup (leftConstEnds I ψ l)), ψ z = l := by
  obtain ⟨t₀, ht₀⟩ := hne
  have hinf_lt : eInf I < eSup (leftConstEnds I ψ l) :=
    (eInf_lt_coe_of_mem_isOpen hI.isOpen ht₀.1).trans_le (coe_le_eSup ht₀)
  have hconst : ∀ z ∈ eIoo (eInf I) (eSup (leftConstEnds I ψ l)), ψ z = l := by
    intro z hz
    have hlt : (z : EReal) < sSup (((↑) : ℝ → EReal) '' leftConstEnds I ψ l) := hz.2
    obtain ⟨_, ⟨t, ht, rfl⟩, hzt⟩ := lt_sSup_iff.mp hlt
    exact ht.2 z ⟨hz.1, hzt⟩
  have hsup_le : eSup (leftConstEnds I ψ l) ≤ eSup I := by
    rw [eSup_def, eSup_def]
    exact sSup_le_sSup (Set.image_mono fun _ ht ↦ ht.1)
  have hsup_lt : eSup (leftConstEnds I ψ l) < eSup I := by
    refine hsup_le.lt_of_ne fun heq ↦ hnc (constOn_iff.mpr ⟨l, fun z hz ↦ hconst z ?_⟩)
    rw [heq, ← hI.eq_eIoo]
    exact hz
  exact ⟨hinf_lt, hsup_lt, hconst⟩

private lemma rightConstEnds_props {I : Set ℝ} (hI : IsOpenInterval I) {ψ : ℝ → ℝ}
    (hnc : ¬ ConstOn ψ I) {ν : ℝ} (hne : (rightConstEnds I ψ ν).Nonempty) :
    eInf I < eInf (rightConstEnds I ψ ν) ∧ eInf (rightConstEnds I ψ ν) < eSup I ∧
      ∀ z ∈ eIoo (eInf (rightConstEnds I ψ ν)) (eSup I), ψ z = ν := by
  obtain ⟨t₀, ht₀⟩ := hne
  have hlt_sup : eInf (rightConstEnds I ψ ν) < eSup I :=
    (eInf_le_coe ht₀).trans_lt (coe_lt_eSup_of_mem_isOpen hI.isOpen ht₀.1)
  have hconst : ∀ z ∈ eIoo (eInf (rightConstEnds I ψ ν)) (eSup I), ψ z = ν := by
    intro z hz
    have hlt : sInf (((↑) : ℝ → EReal) '' rightConstEnds I ψ ν) < (z : EReal) := hz.1
    obtain ⟨_, ⟨t, ht, rfl⟩, htz⟩ := sInf_lt_iff.mp hlt
    exact ht.2 z ⟨htz, hz.2⟩
  have hle_inf : eInf I ≤ eInf (rightConstEnds I ψ ν) := by
    rw [eInf_def, eInf_def]
    exact sInf_le_sInf (Set.image_mono fun _ ht ↦ ht.1)
  have hinf_lt : eInf I < eInf (rightConstEnds I ψ ν) := by
    refine hle_inf.lt_of_ne fun heq ↦ hnc (constOn_iff.mpr ⟨ν, fun z hz ↦ hconst z ?_⟩)
    rw [← heq, ← hI.eq_eIoo]
    exact hz
  exact ⟨hinf_lt, hlt_sup, hconst⟩

private lemma eSup_leftConstEnds_le_eInf_rightConstEnds {I : Set ℝ} (hI : IsOpenInterval I)
    {ψ : ℝ → ℝ} (hnc : ¬ ConstOn ψ I) (l ν : ℝ) :
    eSup (leftConstEnds I ψ l) ≤ eInf (rightConstEnds I ψ ν) := by
  rw [eSup_def, eInf_def]
  refine sSup_le ?_
  rintro _ ⟨t₁, ht₁, rfl⟩
  refine le_sInf ?_
  rintro _ ⟨t₂, ht₂, rfl⟩
  rw [EReal.coe_le_coe_iff]
  by_contra! hlt
  let w : ℝ := (t₂ + t₁) / 2
  have hw₁ : w ∈ eIoo (eInf I) (t₁ : EReal) :=
    ⟨(eInf_lt_coe_of_mem_isOpen hI.isOpen ht₂.1).trans
        (EReal.coe_lt_coe_iff.mpr (by dsimp [w]; linarith)),
      EReal.coe_lt_coe_iff.mpr (by dsimp [w]; linarith)⟩
  have hw₂ : w ∈ eIoo (t₂ : EReal) (eSup I) :=
    ⟨EReal.coe_lt_coe_iff.mpr (by dsimp [w]; linarith),
      (EReal.coe_lt_coe_iff.mpr (by dsimp [w]; linarith)).trans
        (coe_lt_eSup_of_mem_isOpen hI.isOpen ht₁.1)⟩
  have hlv : l = ν := (ht₁.2 w hw₁).symm.trans (ht₂.2 w hw₂)
  apply hnc
  refine constOn_iff.mpr ⟨l, fun z hz ↦ ?_⟩
  have hz_eIoo : z ∈ eIoo (eInf I) (eSup I) := hI.eq_eIoo ▸ hz
  rcases lt_or_ge z t₁ with hzt₁ | ht₁z
  · exact ht₁.2 z ⟨hz_eIoo.1, EReal.coe_lt_coe_iff.mpr hzt₁⟩
  · exact (ht₂.2 z ⟨EReal.coe_lt_coe_iff.mpr (hlt.trans_le ht₁z), hz_eIoo.2⟩).trans hlv.symm

private lemma mem_diff_end_intervals_iff {I : Set ℝ} (hI : IsOpenInterval I) {a b : EReal} {x : ℝ} :
    x ∈ I \ (eIoo (eInf I) a ∪ eIoo b (eSup I)) ↔
      x ∈ I ∧ a ≤ (x : EReal) ∧ (x : EReal) ≤ b := by
  constructor
  · rintro ⟨hxI, hxnot⟩
    have hx_eIoo : x ∈ eIoo (eInf I) (eSup I) := hI.eq_eIoo ▸ hxI
    refine ⟨hxI, ?_, ?_⟩
    · by_contra! hlt
      exact hxnot (Or.inl ⟨hx_eIoo.1, hlt⟩)
    · by_contra! hlt
      exact hxnot (Or.inr ⟨hlt, hx_eIoo.2⟩)
  · rintro ⟨hxI, hax, hxb⟩
    refine ⟨hxI, ?_⟩
    rw [Set.mem_union, not_or, mem_eIoo, mem_eIoo]
    exact ⟨fun h ↦ h.2.not_ge hax, fun h ↦ h.1.not_ge hxb⟩

private lemma middle_complement_props {I : Set ℝ} (hI : IsOpenInterval I) {a b : EReal}
    (ha : eInf I ≤ a) (hab : a ≤ b) (hb : b ≤ eSup I) (ha_lt : a < eSup I) (hb_gt : eInf I < b) :
    let U := eIoo (eInf I) a
    let V := eIoo b (eSup I)
    let K := I \ (U ∪ V)
    U ≠ I ∧ V ≠ I ∧ K.Nonempty ∧ K.OrdConnected ∧ IsClosed ((Subtype.val : I → ℝ) ⁻¹' K) := by
  dsimp only
  have hKne : (I \ (eIoo (eInf I) a ∪ eIoo b (eSup I))).Nonempty := by
    rcases hab.lt_or_eq with hlt | heq
    · obtain ⟨x, hax, hxb⟩ := eIoo_nonempty_iff.mpr hlt
      have hxI : x ∈ I := hI.eq_eIoo ▸ ⟨ha.trans_lt hax, hxb.trans_le hb⟩
      exact ⟨x, (mem_diff_end_intervals_iff hI).mpr ⟨hxI, hax.le, hxb.le⟩⟩
    · have hne_bot : a ≠ ⊥ := (bot_le.trans_lt (heq ▸ hb_gt)).ne'
      have hne_top : a ≠ ⊤ := (ha_lt.trans_le le_top).ne
      let x : ℝ := a.toReal
      have hx_coe : (x : EReal) = a := EReal.coe_toReal hne_top hne_bot
      have hxI : x ∈ I := by
        rw [hI.eq_eIoo, mem_eIoo, hx_coe]
        exact ⟨heq ▸ hb_gt, ha_lt⟩
      exact ⟨x, (mem_diff_end_intervals_iff hI).mpr ⟨hxI, hx_coe.ge, hx_coe.le.trans heq.le⟩⟩
  have ⟨x₀, hx₀⟩ := hKne
  have hUne : eIoo (eInf I) a ≠ I := fun heq ↦ hx₀.2 (Or.inl (by rw [heq]; exact hx₀.1))
  have hVne : eIoo b (eSup I) ≠ I := fun heq ↦ hx₀.2 (Or.inr (by rw [heq]; exact hx₀.1))
  have hKord : (I \ (eIoo (eInf I) a ∪ eIoo b (eSup I))).OrdConnected := by
    refine ⟨fun x hx y hy z hz ↦ ?_⟩
    rcases (mem_diff_end_intervals_iff hI).mp hx with ⟨hxI, hax, _⟩
    rcases (mem_diff_end_intervals_iff hI).mp hy with ⟨hyI, _, hyb⟩
    exact (mem_diff_end_intervals_iff hI).mpr ⟨hI.ordConnected.out hxI hyI hz,
      hax.trans (EReal.coe_le_coe_iff.mpr hz.1), (EReal.coe_le_coe_iff.mpr hz.2).trans hyb⟩
  have hKcl : IsClosed ((Subtype.val : I → ℝ) ⁻¹' (I \ (eIoo (eInf I) a ∪ eIoo b (eSup I)))) := by
    have hpre : (Subtype.val : I → ℝ) ⁻¹' (I \ (eIoo (eInf I) a ∪ eIoo b (eSup I))) =
        ((Subtype.val : I → ℝ) ⁻¹' (eIoo (eInf I) a ∪ eIoo b (eSup I)))ᶜ := by
      ext ⟨z, hz⟩
      simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_compl_iff, hz, true_and]
    rw [hpre]
    exact (((isOpen_eIoo _ _).union (isOpen_eIoo _ _)).preimage
      continuous_subtype_val).isClosed_compl
  exact ⟨hUne, hVne, hKne, hKord, hKcl⟩

private lemma end_interval_choice_props {I : Set ℝ} (hI : IsOpenInterval I) {ψ : ℝ → ℝ}
    (hnc : ¬ ConstOn ψ I) {hasL hasR : Prop} [Decidable hasL] [Decidable hasR] {l ν : ℝ}
    (hL_ne : hasL → (leftConstEnds I ψ l).Nonempty)
    (hR_ne : hasR → (rightConstEnds I ψ ν).Nonempty) :
    let a : EReal := if hasL then eSup (leftConstEnds I ψ l) else eInf I
    let b : EReal := if hasR then eInf (rightConstEnds I ψ ν) else eSup I
    eInf I ≤ a ∧ a ≤ b ∧ b ≤ eSup I ∧ a < eSup I ∧ eInf I < b ∧
      (∀ x ∈ eIoo (eInf I) a, ψ x = l) ∧ (∀ x ∈ eIoo b (eSup I), ψ x = ν) := by
  dsimp only
  have ha : eInf I ≤ (if hasL then eSup (leftConstEnds I ψ l) else eInf I) ∧
      (if hasL then eSup (leftConstEnds I ψ l) else eInf I) < eSup I ∧
      ∀ x ∈ eIoo (eInf I) (if hasL then eSup (leftConstEnds I ψ l) else eInf I), ψ x = l := by
    by_cases hL : hasL
    · obtain ⟨h1, h2, h3⟩ := leftConstEnds_props hI hnc (hL_ne hL)
      simp only [hL, ↓reduceIte]
      exact ⟨h1.le, h2, h3⟩
    · simp only [hL, ↓reduceIte, le_rfl, hI.eInf_lt_eSup, eIoo_self, Set.mem_empty_iff_false,
        IsEmpty.forall_iff, implies_true, and_self]
  have hb : eInf I < (if hasR then eInf (rightConstEnds I ψ ν) else eSup I) ∧
      (if hasR then eInf (rightConstEnds I ψ ν) else eSup I) ≤ eSup I ∧
      ∀ x ∈ eIoo (if hasR then eInf (rightConstEnds I ψ ν) else eSup I) (eSup I), ψ x = ν := by
    by_cases hR : hasR
    · obtain ⟨h1, h2, h3⟩ := rightConstEnds_props hI hnc (hR_ne hR)
      simp only [hR, ↓reduceIte]
      exact ⟨h1, h2.le, h3⟩
    · simp only [hR, ↓reduceIte, le_rfl, hI.eInf_lt_eSup, eIoo_self, Set.mem_empty_iff_false,
        IsEmpty.forall_iff, implies_true, and_self]
  have hab : (if hasL then eSup (leftConstEnds I ψ l) else eInf I) ≤
      (if hasR then eInf (rightConstEnds I ψ ν) else eSup I) := by
    by_cases hL : hasL
    · by_cases hR : hasR
      · simp only [hL, hR, ↓reduceIte]
        exact eSup_leftConstEnds_le_eInf_rightConstEnds hI hnc l ν
      · simp only [hR, ↓reduceIte]; exact ha.2.1.le
    · simp only [hL, ↓reduceIte]; exact hb.1.le
  exact ⟨ha.1, hab, hb.2.1, ha.2.1, hb.1, ha.2.2, hb.2.2⟩

private lemma measurableCase2Strict_of_not_constOn {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    (hI₂ : IsOpenInterval I₂) {φ ψ₁ ψ₂ : ℝ → ℝ} (hsol : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂)
    (hφ : NullMeasurable φ (volume.restrict (midpointSet I₁ I₂)))
    (hpos : 0 < volume (suppOn φ (midpointSet I₁ I₂)))
    (hnc₁ : ¬ ConstOn ψ₁ I₁) (hnc₂ : ¬ ConstOn ψ₂ I₂) :
    MeasurableCase2Strict I₁ I₂ φ ψ₁ ψ₂ := by
  classical
  let hasL : Prop := ∃ l : ℝ, (leftConstEnds I₁ ψ₁ l).Nonempty ∧ (leftConstEnds I₂ ψ₂ l).Nonempty
  let hasR : Prop := ∃ ν : ℝ, (rightConstEnds I₁ ψ₁ ν).Nonempty ∧ (rightConstEnds I₂ ψ₂ ν).Nonempty
  let l : ℝ := if hL : hasL then hL.choose else 0
  let ν : ℝ := if hR : hasR then hR.choose else 0
  let a₁ : EReal := if hasL then eSup (leftConstEnds I₁ ψ₁ l) else eInf I₁
  let a₂ : EReal := if hasL then eSup (leftConstEnds I₂ ψ₂ l) else eInf I₂
  let b₁ : EReal := if hasR then eInf (rightConstEnds I₁ ψ₁ ν) else eSup I₁
  let b₂ : EReal := if hasR then eInf (rightConstEnds I₂ ψ₂ ν) else eSup I₂
  let U₁ : Set ℝ := eIoo (eInf I₁) a₁
  let V₁ : Set ℝ := eIoo b₁ (eSup I₁)
  let K₁ : Set ℝ := I₁ \ (U₁ ∪ V₁)
  let U₂ : Set ℝ := eIoo (eInf I₂) a₂
  let V₂ : Set ℝ := eIoo b₂ (eSup I₂)
  let K₂ : Set ℝ := I₂ \ (U₂ ∪ V₂)
  have hL_spec : hasL → (leftConstEnds I₁ ψ₁ l).Nonempty ∧ (leftConstEnds I₂ ψ₂ l).Nonempty := by
    intro hL
    have hl_eq : l = hL.choose := by simp only [l, hL, ↓reduceDIte]
    exact hl_eq ▸ hL.choose_spec
  have hR_spec : hasR → (rightConstEnds I₁ ψ₁ ν).Nonempty ∧ (rightConstEnds I₂ ψ₂ ν).Nonempty := by
    intro hR
    have hν_eq : ν = hR.choose := by simp only [ν, hR, ↓reduceDIte]
    exact hν_eq ▸ hR.choose_spec
  obtain ⟨ha₁_ge, hab₁, hb₁_le, ha₁_lt, hb₁_gt, hψ₁U, hψ₁V⟩ :=
    end_interval_choice_props hI₁ hnc₁ (fun hL ↦ (hL_spec hL).1) (fun hR ↦ (hR_spec hR).1)
  obtain ⟨ha₂_ge, hab₂, hb₂_le, ha₂_lt, hb₂_gt, hψ₂U, hψ₂V⟩ :=
    end_interval_choice_props hI₂ hnc₂ (fun hL ↦ (hL_spec hL).2) (fun hR ↦ (hR_spec hR).2)
  have hpt_mem : ∀ {c₁ c₂ : ℝ}, c₁ ∈ I₁ → c₂ ∈ I₂ →
      (∀ δ : ℝ, 0 < δ → 0 < volume (suppOn φ (midpointSet I₁ I₂) ∩
        Set.Icc ((c₁ + c₂) / 2) ((c₁ + c₂) / 2 + δ))) →
      (c₁ ∈ U₁ ∧ c₂ ∈ U₂) ∨ (c₁ ∈ V₁ ∧ c₂ ∈ V₂) := by
    intro c₁ c₂ hc₁ hc₂ hs
    rcases prop_end_constant_exclusive hI₁ hI₂ hsol hφ hc₁ hc₂ hs with h1 | h2 | h3
    · rcases propEndCase1_iff.mp (propEndCase1Strict_iff.mp h1).1 with
        ⟨l', P₁, P₂, hP₁, hP₁I₁, hc₁P₁, heInf₁, hP₂, hP₂I₂, hc₂P₂, heInf₂, hψ₁P₁, hψ₂P₂⟩
      obtain ⟨t₁, ht₁, hc₁t₁⟩ := exists_mem_leftConstEnds_of_openInterval hP₁ hP₁I₁.subset hc₁P₁
        heInf₁ hψ₁P₁
      obtain ⟨t₂, ht₂, hc₂t₂⟩ := exists_mem_leftConstEnds_of_openInterval hP₂ hP₂I₂.subset hc₂P₂
        heInf₂ hψ₂P₂
      have hL : hasL := ⟨l', ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
      have hl' : l' = l := leftConstEnds_unique hI₁ ⟨t₁, ht₁⟩ (hL_spec hL).1
      have ha₁_eq : a₁ = eSup (leftConstEnds I₁ ψ₁ l) := by simp only [a₁, hL, ↓reduceIte]
      have ha₂_eq : a₂ = eSup (leftConstEnds I₂ ψ₂ l) := by simp only [a₂, hL, ↓reduceIte]
      left
      exact ⟨⟨eInf_lt_coe_of_mem_isOpen hI₁.isOpen hc₁,
          ha₁_eq ▸ (EReal.coe_lt_coe_iff.mpr hc₁t₁).trans_le (coe_le_eSup (hl' ▸ ht₁))⟩,
        ⟨eInf_lt_coe_of_mem_isOpen hI₂.isOpen hc₂,
          ha₂_eq ▸ (EReal.coe_lt_coe_iff.mpr hc₂t₂).trans_le (coe_le_eSup (hl' ▸ ht₂))⟩⟩
    · rcases propEndCase2_iff.mp (propEndCase2Strict_iff.mp h2).1 with
        ⟨ν', Q₁, Q₂, hQ₁, hQ₁I₁, hc₁Q₁, heSup₁, hQ₂, hQ₂I₂, hc₂Q₂, heSup₂, hψ₁Q₁, hψ₂Q₂⟩
      obtain ⟨t₁, ht₁, ht₁c₁⟩ := exists_mem_rightConstEnds_of_openInterval hQ₁ hQ₁I₁.subset hc₁Q₁
        heSup₁ hψ₁Q₁
      obtain ⟨t₂, ht₂, ht₂c₂⟩ := exists_mem_rightConstEnds_of_openInterval hQ₂ hQ₂I₂.subset hc₂Q₂
        heSup₂ hψ₂Q₂
      have hR : hasR := ⟨ν', ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
      have hν' : ν' = ν := rightConstEnds_unique hI₁ ⟨t₁, ht₁⟩ (hR_spec hR).1
      have hb₁_eq : b₁ = eInf (rightConstEnds I₁ ψ₁ ν) := by simp only [b₁, hR, ↓reduceIte]
      have hb₂_eq : b₂ = eInf (rightConstEnds I₂ ψ₂ ν) := by simp only [b₂, hR, ↓reduceIte]
      right
      exact ⟨⟨hb₁_eq ▸ (eInf_le_coe (hν' ▸ ht₁)).trans_lt (EReal.coe_lt_coe_iff.mpr ht₁c₁),
          coe_lt_eSup_of_mem_isOpen hI₁.isOpen hc₁⟩,
        ⟨hb₂_eq ▸ (eInf_le_coe (hν' ▸ ht₂)).trans_lt (EReal.coe_lt_coe_iff.mpr ht₂c₂),
          coe_lt_eSup_of_mem_isOpen hI₂.isOpen hc₂⟩⟩
    · exact False.elim ((propEndCase3_iff.mp h3).elim hnc₁ hnc₂)
  have hUV_ne : (U₁.Nonempty ∧ U₂.Nonempty) ∨ (V₁.Nonempty ∧ V₂.Nonempty) := by
    obtain ⟨s₀, hs₀_mem, hs₀_pos⟩ := coro_positive_measure hI₁ hI₂ hφ hpos
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hs₀_eq⟩ := mem_midpointSet.mp (mem_suppOn.mp hs₀_mem).1
    rcases hpt_mem hγ₁ hγ₂ (hs₀_eq.symm ▸ hs₀_pos) with ⟨hγ₁U₁, hγ₂U₂⟩ | ⟨hγ₁V₁, hγ₂V₂⟩
    · exact Or.inl ⟨⟨γ₁, hγ₁U₁⟩, ⟨γ₂, hγ₂U₂⟩⟩
    · exact Or.inr ⟨⟨γ₁, hγ₁V₁⟩, ⟨γ₂, hγ₂V₂⟩⟩
  have hvol0 :
      volume ((midpointSet K₁ I₂ ∪ midpointSet I₁ K₂) ∩ suppOn φ (midpointSet I₁ I₂)) = 0 := by
    by_contra hne0
    have hM_open : IsOpen (midpointSet K₁ I₂ ∪ midpointSet I₁ K₂) :=
      (isOpen_midpointSet_right K₁ hI₂.isOpen).union (isOpen_midpointSet_left hI₁.isOpen K₂)
    have hnull : NullMeasurableSet
        ((midpointSet K₁ I₂ ∪ midpointSet I₁ K₂) ∩ suppOn φ (midpointSet I₁ I₂)) volume :=
      hM_open.measurableSet.nullMeasurableSet.inter
        (nullMeasurableSet_suppOn hφ (hI₁.midpointSet hI₂).isOpen.measurableSet)
    obtain ⟨s₀, hs₀, hs₀_pos⟩ := prop_measure hnull (pos_iff_ne_zero.mpr hne0)
    have hs₀_supp : ∀ δ : ℝ, 0 < δ →
        0 < volume (suppOn φ (midpointSet I₁ I₂) ∩ Set.Icc s₀ (s₀ + δ)) := fun δ hδ ↦
      (hs₀_pos δ hδ).trans_le (measure_mono (Set.inter_subset_inter_left _ Set.inter_subset_right))
    rcases hs₀.1 with ⟨c₁, hc₁K₁, c₂, hc₂I₂, rfl⟩ | ⟨c₁, hc₁I₁, c₂, hc₂K₂, rfl⟩
    · rcases hpt_mem hc₁K₁.1 hc₂I₂ hs₀_supp with ⟨hc₁U₁, _⟩ | ⟨hc₁V₁, _⟩
      · exact hc₁K₁.2 (Or.inl hc₁U₁)
      · exact hc₁K₁.2 (Or.inr hc₁V₁)
    · rcases hpt_mem hc₁I₁ hc₂K₂.1 hs₀_supp with ⟨_, hc₂U₂⟩ | ⟨_, hc₂V₂⟩
      · exact hc₂K₂.2 (Or.inl hc₂U₂)
      · exact hc₂K₂.2 (Or.inr hc₂V₂)
  obtain ⟨hU₁ne, hV₁ne, hK₁ne, hK₁ord, hK₁cl⟩ :=
    middle_complement_props hI₁ ha₁_ge hab₁ hb₁_le ha₁_lt hb₁_gt
  obtain ⟨hU₂ne, hV₂ne, hK₂ne, hK₂ord, hK₂cl⟩ :=
    middle_complement_props hI₂ ha₂_ge hab₂ hb₂_le ha₂_lt hb₂_gt
  exact measurableCase2Strict_iff.mpr
    ⟨measurableCase2_iff.mpr ⟨l, ν, a₁, b₁, a₂, b₂, ha₁_ge, hab₁, hb₁_le, ha₂_ge, hab₂, hb₂_le,
      hU₁ne, hV₁ne, hU₂ne, hV₂ne, hUV_ne,
      fun x hx y hy ↦ ⟨hψ₁U x hx, hψ₂U y hy⟩, fun x hx y hy ↦ ⟨hψ₁V x hx, hψ₂V y hy⟩,
      hK₁ne, hK₁ord, hK₁cl, hK₂ne, hK₂ord, hK₂cl, hvol0⟩, hpos, hnc₁, hnc₂⟩

/-! ### 3. Reflected Support Decomposition when One Factor is Constant (Case 3) -/

private lemma case3OnStrict_of_constOn_right {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    (hI₂ : IsOpenInterval I₂) {φ ψ₁ ψ₂ : ℝ → ℝ} (hsol : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂)
    (hpos : 0 < volume (suppOn φ (midpointSet I₁ I₂)))
    (hnc₁ : ¬ ConstOn ψ₁ I₁) (hc₂ : ConstOn ψ₂ I₂) :
    Case3OnStrict I₁ I₂ φ ψ₁ ψ₂ := by
  obtain ⟨l, hψ₂⟩ := constOn_iff.mp hc₂
  let J : Set ℝ := midpointSet I₁ I₂
  let S : Set ℝ := reflectSet I₂ (suppOn φ J) ∩ I₁
  have hS_open : IsOpen S := (isOpen_reflectSet_left hI₂.isOpen (suppOn φ J)).inter hI₁.isOpen
  obtain ⟨𝒰, hcnt, hdisj, hmem, hunion⟩ := isOpen_eq_sUnion_countable_openIntervals hS_open
  have hψ₁_union : ∀ z ∈ ⋃₀ 𝒰, ψ₁ z = l := by
    intro z hz
    rw [hunion] at hz
    obtain ⟨hz_refl, hzI₁⟩ := hz
    obtain ⟨s, hs, w, hwI₂, hsw⟩ := mem_reflectSet.mp hz_refl
    have hmid : (z + w) / 2 = s := by linarith
    have heq : φ ((z + w) / 2) * (ψ₁ z - ψ₂ w) = 0 :=
      (isAltFuncEqSolution_iff.mp hsol) z hzI₁ w hwI₂
    rw [hmid] at heq
    have hne : φ s ≠ 0 := (mem_suppOn.mp hs).2
    have hzw : ψ₁ z = ψ₂ w := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hne)
    exact hzw.trans (hψ₂ w hwI₂)
  have hunion_ne : ⋃₀ 𝒰 ≠ I₁ := fun heq ↦ hnc₁ (constOn_iff.mpr ⟨l, heq ▸ hψ₁_union⟩)
  have hsub : ∀ U ∈ 𝒰, IsOpenInterval U ∧ U ⊂ I₁ := by
    intro U hU
    have hUI₁ : U ⊆ I₁ :=
      (Set.subset_sUnion_of_mem hU).trans (hunion.subset.trans Set.inter_subset_right)
    refine ⟨hmem U hU, Set.ssubset_iff_subset_ne.mpr ⟨hUI₁, fun heq ↦ hunion_ne ?_⟩⟩
    exact Set.Subset.antisymm (hunion.subset.trans Set.inter_subset_right)
      (heq ▸ Set.subset_sUnion_of_mem hU)
  have hφ_zero : ∀ t ∈ midpointSet (I₁ \ ⋃₀ 𝒰) I₂, φ t = 0 := by
    intro t ht
    obtain ⟨z, ⟨hzI₁, hznot⟩, w, hwI₂, hzw⟩ := mem_midpointSet.mp ht
    by_contra hne0
    have htJ : t ∈ J := mem_midpointSet.mpr ⟨z, hzI₁, w, hwI₂, hzw⟩
    have htsupp : t ∈ suppOn φ J := mem_suppOn.mpr ⟨htJ, hne0⟩
    have hz_refl : z ∈ reflectSet I₂ (suppOn φ J) :=
      mem_reflectSet.mpr ⟨t, htsupp, w, hwI₂, by linarith⟩
    have hzS : z ∈ ⋃₀ 𝒰 := hunion.symm ▸ ⟨hz_refl, hzI₁⟩
    exact hznot hzS
  exact case3OnStrict_iff.mpr
    ⟨case3On_iff.mpr ⟨l, hψ₂, 𝒰, hcnt, hdisj, hsub, hunion_ne, hψ₁_union, hφ_zero⟩, hpos, hnc₁⟩

/-! ### 4. Main Classification Theorems for Measurable Solutions -/

/-- **Exclusive classification of measurable solutions**: for nonempty open intervals
`I₁, I₂ : Set ℝ`, every solution `(φ, ψ₁, ψ₂)` of the alternative functional equation on `I₁ × I₂`
with `φ` null-measurable with respect to `volume.restrict (midpointSet I₁ I₂)` satisfies at least
one (and, by `measurableCase1_disjoint_measurableCase2Strict`,
`measurableCase1_disjoint_measurableCase3Strict`, and
`measurableCase2Strict_disjoint_measurableCase3Strict`, exactly one) of `MeasurableCase1`,
`MeasurableCase2Strict`, or `MeasurableCase3Strict`. -/
theorem thm_main_measurable_exclusive {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    (hI₂ : IsOpenInterval I₂) {φ ψ₁ ψ₂ : ℝ → ℝ} (hsol : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂)
    (hφ : NullMeasurable φ (volume.restrict (midpointSet I₁ I₂))) :
    MeasurableCase1 I₁ I₂ φ ψ₁ ψ₂ ∨ MeasurableCase2Strict I₁ I₂ φ ψ₁ ψ₂ ∨
      MeasurableCase3Strict I₁ I₂ φ ψ₁ ψ₂ := by
  by_cases h1 : MeasurableCase1 I₁ I₂ φ ψ₁ ψ₂
  · exact Or.inl h1
  have h1' := h1
  rw [measurableCase1_iff, not_or] at h1'
  obtain ⟨hne0, hnot_common⟩ := h1'
  have hpos : 0 < volume (suppOn φ (midpointSet I₁ I₂)) := pos_iff_ne_zero.mpr hne0
  by_cases hc₁ : ConstOn ψ₁ I₁
  · by_cases hc₂ : ConstOn ψ₂ I₂
    · obtain ⟨l₁, hψ₁⟩ := constOn_iff.mp hc₁
      obtain ⟨l₂, hψ₂⟩ := constOn_iff.mp hc₂
      obtain ⟨s, hs⟩ := nonempty_of_measure_ne_zero hne0
      obtain ⟨hsJ, hφs⟩ := mem_suppOn.mp hs
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_midpointSet.mp hsJ
      have heq : φ ((x + y) / 2) * (ψ₁ x - ψ₂ y) = 0 := (isAltFuncEqSolution_iff.mp hsol) x hx y hy
      have hxy : ψ₁ x = ψ₂ y := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hφs)
      have hl : l₁ = l₂ := (hψ₁ x hx).symm.trans (hxy.trans (hψ₂ y hy))
      exact False.elim (hnot_common ⟨l₁, hψ₁, fun y hy ↦ (hψ₂ y hy).trans hl.symm⟩)
    · have hpos' : 0 < volume (suppOn φ (midpointSet I₂ I₁)) := by
        simpa only [midpointSet_comm] using hpos
      exact Or.inr (Or.inr (measurableCase3Strict_iff.mpr
        (Or.inl (case3OnStrict_of_constOn_right hI₂ hI₁ hsol.symm hpos' hc₂ hc₁))))
  · by_cases hc₂ : ConstOn ψ₂ I₂
    · exact Or.inr (Or.inr (measurableCase3Strict_iff.mpr
        (Or.inr (case3OnStrict_of_constOn_right hI₁ hI₂ hsol hpos hc₁ hc₂))))
    · exact Or.inr (Or.inl
        (measurableCase2Strict_of_not_constOn hI₁ hI₂ hsol hφ hpos hc₁ hc₂))

/-- **Classification of measurable solutions**: for nonempty open intervals `I₁, I₂ : Set ℝ`, every
solution `(φ, ψ₁, ψ₂)` of the alternative functional equation on `I₁ × I₂` with `φ` null-measurable
with respect to `volume.restrict (midpointSet I₁ I₂)` satisfies `MeasurableCase1`,
`MeasurableCase2`, or `MeasurableCase3`. -/
theorem thm_main_measurable {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁) (hI₂ : IsOpenInterval I₂)
    {φ ψ₁ ψ₂ : ℝ → ℝ} (hsol : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂)
    (hφ : NullMeasurable φ (volume.restrict (midpointSet I₁ I₂))) :
    MeasurableCase1 I₁ I₂ φ ψ₁ ψ₂ ∨ MeasurableCase2 I₁ I₂ φ ψ₁ ψ₂ ∨
      MeasurableCase3 I₁ I₂ φ ψ₁ ψ₂ := by
  rcases thm_main_measurable_exclusive hI₁ hI₂ hsol hφ with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl (measurableCase2Strict_iff.mp h2).1)
  · refine Or.inr (Or.inr (measurableCase3_iff.mpr ?_))
    rcases measurableCase3Strict_iff.mp h3 with hc | hc
    · exact Or.inl (case3OnStrict_iff.mp hc).1
    · exact Or.inr (case3OnStrict_iff.mp hc).1

/-- **Indexed classification of measurable solutions**: for nonempty open intervals
`I₁, I₂ : Set ℝ`, every solution `(φ, ψ₁, ψ₂)` of the alternative functional equation on `I₁ × I₂`
with `φ` null-measurable with respect to `volume.restrict (midpointSet I₁ I₂)` satisfies
`MeasurableCase1`, `MeasurableCase2`, or the indexed open-interval decomposition
`Case3OnIndexed I₂ I₁ φ ψ₂ ψ₁ ∨ Case3OnIndexed I₁ I₂ φ ψ₁ ψ₂`. -/
theorem thm_main_measurable_indexed {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    (hI₂ : IsOpenInterval I₂) {φ ψ₁ ψ₂ : ℝ → ℝ} (hsol : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂)
    (hφ : NullMeasurable φ (volume.restrict (midpointSet I₁ I₂))) :
    MeasurableCase1 I₁ I₂ φ ψ₁ ψ₂ ∨ MeasurableCase2 I₁ I₂ φ ψ₁ ψ₂ ∨
      (Case3OnIndexed I₂ I₁ φ ψ₂ ψ₁ ∨ Case3OnIndexed I₁ I₂ φ ψ₁ ψ₂) := by
  rcases thm_main_measurable_exclusive hI₁ hI₂ hsol hφ with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl (measurableCase2Strict_iff.mp h2).1)
  · refine Or.inr (Or.inr ?_)
    rcases measurableCase3Strict_iff.mp h3 with hc | hc
    · rcases case3OnStrict_iff.mp hc with ⟨hc3, hpos, _⟩
      obtain ⟨t, ht⟩ := nonempty_of_measure_ne_zero hpos.ne'
      obtain ⟨htJ, hφt⟩ := mem_suppOn.mp ht
      exact Or.inl (hc3.to_indexed ⟨t, htJ, hφt⟩)
    · rcases case3OnStrict_iff.mp hc with ⟨hc3, hpos, _⟩
      obtain ⟨t, ht⟩ := nonempty_of_measure_ne_zero hpos.ne'
      obtain ⟨htJ, hφt⟩ := mem_suppOn.mp ht
      exact Or.inr (hc3.to_indexed ⟨t, htJ, hφt⟩)

/-- **Exclusive indexed classification of measurable solutions**: for nonempty open intervals
`I₁, I₂ : Set ℝ`, every solution `(φ, ψ₁, ψ₂)` of the alternative functional equation on `I₁ × I₂`
with `φ` null-measurable with respect to `volume.restrict (midpointSet I₁ I₂)` satisfies at least
one (and, by `measurableCase1_disjoint_measurableCase2Strict`,
`measurableCase1_disjoint_measurableCase3IndexedStrict`, and
`measurableCase2Strict_disjoint_measurableCase3IndexedStrict`, exactly one) of `MeasurableCase1`,
`MeasurableCase2Strict`, or `MeasurableCase3IndexedStrict`. -/
theorem thm_main_measurable_indexed_exclusive {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    (hI₂ : IsOpenInterval I₂) {φ ψ₁ ψ₂ : ℝ → ℝ} (hsol : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂)
    (hφ : NullMeasurable φ (volume.restrict (midpointSet I₁ I₂))) :
    MeasurableCase1 I₁ I₂ φ ψ₁ ψ₂ ∨ MeasurableCase2Strict I₁ I₂ φ ψ₁ ψ₂ ∨
      MeasurableCase3IndexedStrict I₁ I₂ φ ψ₁ ψ₂ := by
  rcases thm_main_measurable_exclusive hI₁ hI₂ hsol hφ with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · refine Or.inr (Or.inr (measurableCase3IndexedStrict_iff.mpr ?_))
    rcases measurableCase3Strict_iff.mp h3 with hc | hc
    · rcases case3OnStrict_iff.mp hc with ⟨hc3, hpos, hnc₂⟩
      obtain ⟨t, ht⟩ := nonempty_of_measure_ne_zero hpos.ne'
      obtain ⟨htJ, hφt⟩ := mem_suppOn.mp ht
      exact Or.inl (case3OnIndexedStrict_iff.mpr ⟨hc3.to_indexed ⟨t, htJ, hφt⟩, hpos, hnc₂⟩)
    · rcases case3OnStrict_iff.mp hc with ⟨hc3, hpos, hnc₁⟩
      obtain ⟨t, ht⟩ := nonempty_of_measure_ne_zero hpos.ne'
      obtain ⟨htJ, hφt⟩ := mem_suppOn.mp ht
      exact Or.inr (case3OnIndexedStrict_iff.mpr ⟨hc3.to_indexed ⟨t, htJ, hφt⟩, hpos, hnc₁⟩)

/-- **Unique classification of measurable solutions**: under the hypotheses of
`thm_main_measurable`, at least one of `MeasurableCase1`, `MeasurableCase2Strict`, or
`MeasurableCase3Strict` holds, and the three cases are pairwise mutually exclusive. -/
theorem thm_main_measurable_unique {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    (hI₂ : IsOpenInterval I₂) {φ ψ₁ ψ₂ : ℝ → ℝ} (hsol : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂)
    (hφ : NullMeasurable φ (volume.restrict (midpointSet I₁ I₂))) :
    (MeasurableCase1 I₁ I₂ φ ψ₁ ψ₂ ∨ MeasurableCase2Strict I₁ I₂ φ ψ₁ ψ₂ ∨
      MeasurableCase3Strict I₁ I₂ φ ψ₁ ψ₂) ∧
    ¬ (MeasurableCase1 I₁ I₂ φ ψ₁ ψ₂ ∧ MeasurableCase2Strict I₁ I₂ φ ψ₁ ψ₂) ∧
    ¬ (MeasurableCase1 I₁ I₂ φ ψ₁ ψ₂ ∧ MeasurableCase3Strict I₁ I₂ φ ψ₁ ψ₂) ∧
    ¬ (MeasurableCase2Strict I₁ I₂ φ ψ₁ ψ₂ ∧ MeasurableCase3Strict I₁ I₂ φ ψ₁ ψ₂) :=
  ⟨thm_main_measurable_exclusive hI₁ hI₂ hsol hφ,
    fun ⟨h1, h2⟩ ↦ measurableCase1_disjoint_measurableCase2Strict h1 h2,
    fun ⟨h1, h3⟩ ↦ measurableCase1_disjoint_measurableCase3Strict h1 h3,
    fun ⟨h2, h3⟩ ↦ measurableCase2Strict_disjoint_measurableCase3Strict h2 h3⟩

end Papers.arxiv_2508_17118
