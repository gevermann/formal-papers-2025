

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

public import Papers.arxiv_2508_17118.MeasurableMain

/-!
# Alternative Functional Equation: Derivative Solutions

Complete characterization of solutions `(φ, ψ₁, ψ₂)` to the alternative functional equation
$$\varphi\!\left(\frac{x + y}{2}\right)(\psi_1(x) - \psi_2(y)) = 0 \qquad (x \in I_1,\, y \in I_2)$$
on nonempty open intervals `I₁, I₂ : Set ℝ` (`Real.IsOpenInterval`) under the assumption that `φ`
is an everywhere derivative (`Papers.arxiv_2508_17118.IsDerivOn`) on `midpointSet I₁ I₂`, from
Section 4 of Péter Tóth's paper *Measurable solutions of an alternative functional equation*
(`arXiv:2508.17118v1`).

Because an everywhere derivative on a nonempty open interval is Lebesgue null-measurable and
vanishes identically whenever it vanishes almost everywhere (`lemm_derivative_ae00`), the
almost-everywhere zero conditions in the measurable classification upgrade to pointwise vanishing
in `DerivCase1` and `DerivCase2`, yielding both a forward classification and a full converse:
1. `DerivCase1`: `φ` vanishes everywhere on `midpointSet I₁ I₂`, or `ψ₁` on `I₁` and `ψ₂` on `I₂`
   equal a single common constant.
2. `DerivCase2Strict` (refining `DerivCase2`): `φ` is nonzero at some point of `midpointSet I₁ I₂`,
   neither `ψ₁` nor `ψ₂` is constant, `ψ₁, ψ₂` share a common constant `l` on open left-end
   subintervals `U₁, U₂` and/or a common constant `ν` on open right-end subintervals `V₁, V₂`, and
   `φ` vanishes everywhere on `midpointSet K₁ I₂ ∪ midpointSet I₁ K₂` for the nonempty
   interior-closed complements `Kᵢ = Iᵢ \ (Uᵢ ∪ Vᵢ)`.
3. `DerivCase3Strict` (refining `DerivCase3`, `Case3OnIndexed`, and `DerivCase3IndexedStrict`):
   `φ` is nonzero at some point of `midpointSet I₁ I₂`, one of `ψ₁, ψ₂` equals a constant `l` on
   its entire domain while the other is non-constant and equals `l` on a proper countable
   pairwise-disjoint union of nonempty open subintervals, off whose midpoints `φ` vanishes
   everywhere.

## Main declarations

* `Papers.arxiv_2508_17118.lemm_derivative_ae00`: an everywhere derivative on a nonempty open
  interval that vanishes almost everywhere vanishes at every point of the interval.
* `Papers.arxiv_2508_17118.derivCase1_disjoint_derivCase2Strict`,
  `Papers.arxiv_2508_17118.derivCase1_disjoint_derivCase3Strict`,
  `Papers.arxiv_2508_17118.derivCase2Strict_disjoint_derivCase3Strict`,
  `Papers.arxiv_2508_17118.derivCase1_disjoint_derivCase3IndexedStrict`,
  `Papers.arxiv_2508_17118.derivCase2Strict_disjoint_derivCase3IndexedStrict`: pairwise mutual
  exclusivity of `DerivCase1`, `DerivCase2Strict`, and `DerivCase3Strict` (as well as
  `DerivCase3IndexedStrict`).
* `Papers.arxiv_2508_17118.thm_main_derivative_exclusive`,
  `Papers.arxiv_2508_17118.thm_main_derivative_unique`: sharp mutually exclusive forward
  classification (`DerivCase1`, `DerivCase2Strict`, or `DerivCase3Strict`) for solutions whose `φ`
  is an everywhere derivative on `midpointSet I₁ I₂`.
* `Papers.arxiv_2508_17118.thm_main_derivative_forward`: verbatim three-case forward disjunction
  (`DerivCase1`, `DerivCase2`, or `DerivCase3`) for derivative solutions on nonempty open intervals.
* `Papers.arxiv_2508_17118.thm_main_derivative_converse`: converse showing that on nonempty open
  intervals `I₁, I₂`, each of `DerivCase1`, `DerivCase2`, and `DerivCase3` implies
  `IsAltFuncEqSolution` without requiring any regularity on `φ`.
* `Papers.arxiv_2508_17118.thm_main_derivative_iff`,
  `Papers.arxiv_2508_17118.thm_main_derivative_exclusive_iff`,
  `Papers.arxiv_2508_17118.thm_main_derivative_indexed_iff`,
  `Papers.arxiv_2508_17118.thm_main_derivative_indexed_exclusive_iff`: necessary and sufficient
  characterizations of solutions `(φ, ψ₁, ψ₂)` when `φ` is an everywhere derivative on
  `midpointSet I₁ I₂`, in verbatim, mutually exclusive, indexed-family, and indexed-exclusive
  forms.

## Source correspondence

From `P-Toth_Measurable_solutions_of_an_alternative_func_eq.tex`:
* `\label{lemm-derivative_ae00}`: `Papers.arxiv_2508_17118.lemm_derivative_ae00`.
* `\label{thm-main_derivative}`: `Papers.arxiv_2508_17118.thm_main_derivative_exclusive`,
  `Papers.arxiv_2508_17118.thm_main_derivative_unique`,
  `Papers.arxiv_2508_17118.thm_main_derivative_forward`,
  `Papers.arxiv_2508_17118.thm_main_derivative_converse`,
  `Papers.arxiv_2508_17118.thm_main_derivative_iff`,
  `Papers.arxiv_2508_17118.thm_main_derivative_exclusive_iff`,
  `Papers.arxiv_2508_17118.thm_main_derivative_indexed_iff`,
  `Papers.arxiv_2508_17118.thm_main_derivative_indexed_exclusive_iff`,
  `Papers.arxiv_2508_17118.derivCase1_disjoint_derivCase2Strict`,
  `Papers.arxiv_2508_17118.derivCase1_disjoint_derivCase3Strict`,
  `Papers.arxiv_2508_17118.derivCase2Strict_disjoint_derivCase3Strict`,
  `Papers.arxiv_2508_17118.derivCase1_disjoint_derivCase3IndexedStrict`,
  `Papers.arxiv_2508_17118.derivCase2Strict_disjoint_derivCase3IndexedStrict`.

## Formalization notes

In `\label{thm-main_derivative}`, the statement that "exactly one" of the three unmodified cases
holds does not hold literally because `DerivCase1`, `DerivCase2`, and `DerivCase3` overlap on
constant or partially constant solutions (`thm_main_all_cases_overlap` and
`thm_main_case2_case3_overlap_not_case1`). `thm_main_derivative_forward`,
`thm_main_derivative_iff`, and `thm_main_derivative_indexed_iff` establish the unmodified
disjunctions and equivalences, while `thm_main_derivative_exclusive`,
`thm_main_derivative_unique`, `thm_main_derivative_exclusive_iff`,
`thm_main_derivative_indexed_exclusive_iff`, and the `*_disjoint_*` theorems establish existence
and mutual exclusivity for the strict predicates `DerivCase1`, `DerivCase2Strict`,
`DerivCase3Strict`, and `DerivCase3IndexedStrict`.
-/

@[expose] public section

namespace Papers.arxiv_2508_17118

open MeasureTheory Real Set

/-! ### 1. Almost-Everywhere Zero Rigidity for Everywhere Derivatives -/

/-- If `Φ : ℝ → ℝ` has derivative `φ x` at every `x` in a nonempty open interval `J` and `φ = 0`
almost everywhere on `J` with respect to Lebesgue measure, then `φ x = 0` for all `x ∈ J`. -/
theorem lemm_derivative_ae00 {J : Set ℝ} (hJ : IsOpenInterval J) {Φ φ : ℝ → ℝ}
    (hΦ : ∀ x ∈ J, HasDerivAt Φ (φ x) x) (hae : ∀ᵐ x ∂volume.restrict J, φ x = 0) :
    ∀ x ∈ J, φ x = 0 :=
  fun _ hx ↦ eqOn_zero_of_hasDerivAt_of_ae_eq_zero hJ hΦ hae hx

private lemma eq_zero_of_isOpenInterval_subset_of_volume_eq_zero {M J : Set ℝ}
    (hM : IsOpenInterval M) (hMJ : M ⊆ J) {φ : ℝ → ℝ} (hderiv : IsDerivOn φ J)
    (hvol : volume (M ∩ suppOn φ J) = 0) :
    ∀ x ∈ M, φ x = 0 := by
  obtain ⟨Φ, hΦ⟩ := isDerivOn_iff.mp hderiv
  have hae : ∀ᵐ x ∂volume.restrict M, φ x = 0 := by
    rw [ae_iff, Measure.restrict_apply' hM.isOpen.measurableSet]
    have heq : {x : ℝ | ¬ φ x = 0} ∩ M = M ∩ suppOn φ J := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_suppOn]
      exact ⟨fun ⟨hφx, hxM⟩ ↦ ⟨hxM, hMJ hxM, hφx⟩, fun ⟨hxM, _, hφx⟩ ↦ ⟨hφx, hxM⟩⟩
    rw [heq]
    exact hvol
  exact lemm_derivative_ae00 hM (fun x hx ↦ hΦ x (hMJ hx)) hae

/-! ### 2. Pairwise Mutual Exclusivity of the Strict Derivative Cases -/

/-- `DerivCase1` and `DerivCase2Strict` are mutually exclusive on any sets `I₁, I₂ : Set ℝ`. -/
theorem derivCase1_disjoint_derivCase2Strict {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ}
    (h1 : DerivCase1 I₁ I₂ φ ψ₁ ψ₂) : ¬ DerivCase2Strict I₁ I₂ φ ψ₁ ψ₂ := by
  intro h2
  rcases derivCase2Strict_iff.mp h2 with ⟨_, ⟨u, hu, hφu⟩, hnc₁, _⟩
  rcases derivCase1_iff.mp h1 with hφ0 | ⟨l, hψ₁, _⟩
  · exact hφu (hφ0 u hu)
  · exact hnc₁ (constOn_iff.mpr ⟨l, hψ₁⟩)

/-- `DerivCase1` and `DerivCase3Strict` are mutually exclusive on any sets `I₁, I₂ : Set ℝ`. -/
theorem derivCase1_disjoint_derivCase3Strict {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ}
    (h1 : DerivCase1 I₁ I₂ φ ψ₁ ψ₂) : ¬ DerivCase3Strict I₁ I₂ φ ψ₁ ψ₂ := by
  intro h3
  rcases derivCase3Strict_iff.mp h3 with ⟨hc3, u, hu, hφu⟩
  rcases derivCase1_iff.mp h1 with hφ0 | ⟨l, hψ₁, hψ₂⟩
  · exact hφu (hφ0 u hu)
  · rcases hc3 with ⟨_, hnc₂⟩ | ⟨_, hnc₁⟩
    · exact hnc₂ (constOn_iff.mpr ⟨l, hψ₂⟩)
    · exact hnc₁ (constOn_iff.mpr ⟨l, hψ₁⟩)

/-- `DerivCase2Strict` and `DerivCase3Strict` are mutually exclusive on any sets
`I₁, I₂ : Set ℝ`. -/
theorem derivCase2Strict_disjoint_derivCase3Strict {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ}
    (h2 : DerivCase2Strict I₁ I₂ φ ψ₁ ψ₂) : ¬ DerivCase3Strict I₁ I₂ φ ψ₁ ψ₂ := by
  intro h3
  rcases derivCase2Strict_iff.mp h2 with ⟨_, _, hnc₁, hnc₂⟩
  rcases (derivCase3Strict_iff.mp h3).1 with ⟨hc3, _⟩ | ⟨hc3, _⟩
  · rcases case3On_iff.mp hc3 with ⟨l, hψ₁, _⟩
    exact hnc₁ (constOn_iff.mpr ⟨l, hψ₁⟩)
  · rcases case3On_iff.mp hc3 with ⟨l, hψ₂, _⟩
    exact hnc₂ (constOn_iff.mpr ⟨l, hψ₂⟩)

private lemma derivCase3Strict_of_indexed {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ}
    (h : DerivCase3IndexedStrict I₁ I₂ φ ψ₁ ψ₂) : DerivCase3Strict I₁ I₂ φ ψ₁ ψ₂ := by
  rcases derivCase3IndexedStrict_iff.mp h with ⟨⟨hidx, hnc₂⟩ | ⟨hidx, hnc₁⟩, hne⟩
  · exact derivCase3Strict_iff.mpr ⟨Or.inl ⟨hidx.to_case3On, hnc₂⟩, hne⟩
  · exact derivCase3Strict_iff.mpr ⟨Or.inr ⟨hidx.to_case3On, hnc₁⟩, hne⟩

/-- `DerivCase1` and `DerivCase3IndexedStrict` are mutually exclusive on any sets
`I₁, I₂ : Set ℝ`. -/
theorem derivCase1_disjoint_derivCase3IndexedStrict {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ}
    (h1 : DerivCase1 I₁ I₂ φ ψ₁ ψ₂) : ¬ DerivCase3IndexedStrict I₁ I₂ φ ψ₁ ψ₂ :=
  fun h3 ↦ derivCase1_disjoint_derivCase3Strict h1 (derivCase3Strict_of_indexed h3)

/-- `DerivCase2Strict` and `DerivCase3IndexedStrict` are mutually exclusive on any sets
`I₁, I₂ : Set ℝ`. -/
theorem derivCase2Strict_disjoint_derivCase3IndexedStrict {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ}
    (h2 : DerivCase2Strict I₁ I₂ φ ψ₁ ψ₂) : ¬ DerivCase3IndexedStrict I₁ I₂ φ ψ₁ ψ₂ :=
  fun h3 ↦ derivCase2Strict_disjoint_derivCase3Strict h2 (derivCase3Strict_of_indexed h3)

/-! ### 3. Forward Classification of Derivative Solutions -/

/-- **Exclusive forward classification of derivative solutions**: for nonempty open intervals
`I₁, I₂ : Set ℝ`, every solution `(φ, ψ₁, ψ₂)` of the alternative functional equation on `I₁ × I₂`
such that `φ` is an everywhere derivative on `midpointSet I₁ I₂` satisfies at least one (and, by
`derivCase1_disjoint_derivCase2Strict`, `derivCase1_disjoint_derivCase3Strict`, and
`derivCase2Strict_disjoint_derivCase3Strict`, exactly one) of `DerivCase1`, `DerivCase2Strict`, or
`DerivCase3Strict`. -/
theorem thm_main_derivative_exclusive {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    (hI₂ : IsOpenInterval I₂) {φ ψ₁ ψ₂ : ℝ → ℝ} (hsol : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂)
    (hderiv : IsDerivOn φ (midpointSet I₁ I₂)) :
    DerivCase1 I₁ I₂ φ ψ₁ ψ₂ ∨ DerivCase2Strict I₁ I₂ φ ψ₁ ψ₂ ∨
      DerivCase3Strict I₁ I₂ φ ψ₁ ψ₂ := by
  let J : Set ℝ := midpointSet I₁ I₂
  have hJ : IsOpenInterval J := hI₁.midpointSet hI₂
  have hφ_meas : NullMeasurable φ (volume.restrict J) := hderiv.nullMeasurable hJ.isOpen
  rcases thm_main_measurable_exclusive hI₁ hI₂ hsol hφ_meas with h1 | h2 | h3
  · left
    rcases measurableCase1_iff.mp h1 with hvol0 | hconst
    · refine derivCase1_iff.mpr (Or.inl ?_)
      have hinter : J ∩ suppOn φ J = suppOn φ J :=
        Set.inter_eq_self_of_subset_right (suppOn_subset φ J)
      exact eq_zero_of_isOpenInterval_subset_of_volume_eq_zero hJ Set.Subset.rfl hderiv
        (hinter.symm ▸ hvol0)
    · exact derivCase1_iff.mpr (Or.inr hconst)
  · right; left
    rcases measurableCase2Strict_iff.mp h2 with ⟨hm2, hpos, hnc₁, hnc₂⟩
    obtain ⟨u, hu⟩ := nonempty_of_measure_ne_zero hpos.ne'
    obtain ⟨huJ, hφu⟩ := mem_suppOn.mp hu
    rcases measurableCase2_iff.mp hm2 with ⟨l, ν, a₁, b₁, a₂, b₂, ha₁, hab₁, hb₁, ha₂, hab₂, hb₂,
      hU₁ne, hV₁ne, hU₂ne, hV₂ne, hne, hψU, hψV,
      hK₁ne, hK₁ord, hK₁cl, hK₂ne, hK₂ord, hK₂cl, hvol0⟩
    let K₁ : Set ℝ := I₁ \ (eIoo (eInf I₁) a₁ ∪ eIoo b₁ (eSup I₁))
    let K₂ : Set ℝ := I₂ \ (eIoo (eInf I₂) a₂ ∪ eIoo b₂ (eSup I₂))
    have hM₁ : IsOpenInterval (midpointSet K₁ I₂) :=
      isOpenInterval_midpointSet_of_nonempty_ordConnected_left hK₁ne hK₁ord hI₂
    have hM₂ : IsOpenInterval (midpointSet I₁ K₂) :=
      isOpenInterval_midpointSet_of_nonempty_ordConnected_right hI₁ hK₂ne hK₂ord
    have hM₁_sub : midpointSet K₁ I₂ ⊆ J := fun _ hz ↦
      let ⟨x, hx, y, hy, heq⟩ := mem_midpointSet.mp hz
      mem_midpointSet.mpr ⟨x, hx.1, y, hy, heq⟩
    have hM₂_sub : midpointSet I₁ K₂ ⊆ J := fun _ hz ↦
      let ⟨x, hx, y, hy, heq⟩ := mem_midpointSet.mp hz
      mem_midpointSet.mpr ⟨x, hx, y, hy.1, heq⟩
    have hvol₁ : volume (midpointSet K₁ I₂ ∩ suppOn φ J) = 0 :=
      measure_mono_null (Set.inter_subset_inter_left _ Set.subset_union_left) hvol0
    have hvol₂ : volume (midpointSet I₁ K₂ ∩ suppOn φ J) = 0 :=
      measure_mono_null (Set.inter_subset_inter_left _ Set.subset_union_right) hvol0
    have hφ0 : ∀ w ∈ midpointSet K₁ I₂ ∪ midpointSet I₁ K₂, φ w = 0 := by
      rintro w (hw₁ | hw₂)
      · exact eq_zero_of_isOpenInterval_subset_of_volume_eq_zero hM₁ hM₁_sub hderiv hvol₁ w hw₁
      · exact eq_zero_of_isOpenInterval_subset_of_volume_eq_zero hM₂ hM₂_sub hderiv hvol₂ w hw₂
    exact derivCase2Strict_iff.mpr ⟨derivCase2_iff.mpr ⟨l, ν, a₁, b₁, a₂, b₂,
      ha₁, hab₁, hb₁, ha₂, hab₂, hb₂, hU₁ne, hV₁ne, hU₂ne, hV₂ne, hne,
      hψU, hψV, hK₁ne, hK₁ord, hK₁cl, hK₂ne, hK₂ord, hK₂cl, hφ0⟩,
      ⟨u, huJ, hφu⟩, hnc₁, hnc₂⟩
  · right; right
    rcases measurableCase3Strict_iff.mp h3 with hc | hc
    · rcases case3OnStrict_iff.mp hc with ⟨hc3, hpos, hnc₂⟩
      rw [midpointSet_comm] at hpos
      obtain ⟨u, hu⟩ := nonempty_of_measure_ne_zero hpos.ne'
      obtain ⟨huJ, hφu⟩ := mem_suppOn.mp hu
      exact derivCase3Strict_iff.mpr ⟨Or.inl ⟨hc3, hnc₂⟩, u, huJ, hφu⟩
    · rcases case3OnStrict_iff.mp hc with ⟨hc3, hpos, hnc₁⟩
      obtain ⟨u, hu⟩ := nonempty_of_measure_ne_zero hpos.ne'
      obtain ⟨huJ, hφu⟩ := mem_suppOn.mp hu
      exact derivCase3Strict_iff.mpr ⟨Or.inr ⟨hc3, hnc₁⟩, u, huJ, hφu⟩

/-- **Unique classification of derivative solutions**: under the hypotheses of
`thm_main_derivative_forward`, at least one of `DerivCase1`, `DerivCase2Strict`, or
`DerivCase3Strict` holds, and the three cases are pairwise mutually exclusive. -/
theorem thm_main_derivative_unique {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    (hI₂ : IsOpenInterval I₂) {φ ψ₁ ψ₂ : ℝ → ℝ} (hsol : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂)
    (hderiv : IsDerivOn φ (midpointSet I₁ I₂)) :
    (DerivCase1 I₁ I₂ φ ψ₁ ψ₂ ∨ DerivCase2Strict I₁ I₂ φ ψ₁ ψ₂ ∨
      DerivCase3Strict I₁ I₂ φ ψ₁ ψ₂) ∧
    ¬ (DerivCase1 I₁ I₂ φ ψ₁ ψ₂ ∧ DerivCase2Strict I₁ I₂ φ ψ₁ ψ₂) ∧
    ¬ (DerivCase1 I₁ I₂ φ ψ₁ ψ₂ ∧ DerivCase3Strict I₁ I₂ φ ψ₁ ψ₂) ∧
    ¬ (DerivCase2Strict I₁ I₂ φ ψ₁ ψ₂ ∧ DerivCase3Strict I₁ I₂ φ ψ₁ ψ₂) :=
  ⟨thm_main_derivative_exclusive hI₁ hI₂ hsol hderiv,
    fun ⟨h1, h2⟩ ↦ derivCase1_disjoint_derivCase2Strict h1 h2,
    fun ⟨h1, h3⟩ ↦ derivCase1_disjoint_derivCase3Strict h1 h3,
    fun ⟨h2, h3⟩ ↦ derivCase2Strict_disjoint_derivCase3Strict h2 h3⟩

/-- **Forward classification of derivative solutions**: for nonempty open intervals
`I₁, I₂ : Set ℝ`, every solution `(φ, ψ₁, ψ₂)` of the alternative functional equation on `I₁ × I₂`
such that `φ` is an everywhere derivative on `midpointSet I₁ I₂` satisfies `DerivCase1`,
`DerivCase2`, or `DerivCase3`. -/
theorem thm_main_derivative_forward {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    (hI₂ : IsOpenInterval I₂) {φ ψ₁ ψ₂ : ℝ → ℝ} (hsol : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂)
    (hderiv : IsDerivOn φ (midpointSet I₁ I₂)) :
    DerivCase1 I₁ I₂ φ ψ₁ ψ₂ ∨ DerivCase2 I₁ I₂ φ ψ₁ ψ₂ ∨ DerivCase3 I₁ I₂ φ ψ₁ ψ₂ := by
  rcases thm_main_derivative_exclusive hI₁ hI₂ hsol hderiv with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl (derivCase2Strict_iff.mp h2).1)
  · refine Or.inr (Or.inr (derivCase3_iff.mpr (measurableCase3_iff.mpr ?_)))
    rcases (derivCase3Strict_iff.mp h3).1 with ⟨hc, _⟩ | ⟨hc, _⟩
    · exact Or.inl hc
    · exact Or.inr hc

/-! ### 4. Converse Implication and Complete Characterization -/

private lemma le_of_mem_left_end_of_mem_diff {I : Set ℝ} (hI : IsOpenInterval I) {a b : EReal}
    {x k : ℝ} (hx : x ∈ eIoo (eInf I) a) (hk : k ∈ I \ (eIoo (eInf I) a ∪ eIoo b (eSup I))) :
    x ≤ k := by
  have hxa : (x : EReal) < a := (mem_eIoo.mp hx).2
  have hak : a ≤ (k : EReal) := by
    by_contra! hlt
    exact hk.2 (Or.inl (mem_eIoo.mpr ⟨eInf_lt_coe_of_mem_isOpen hI.isOpen hk.1, hlt⟩))
  exact (EReal.coe_lt_coe_iff.mp (hxa.trans_le hak)).le

private lemma le_of_mem_diff_of_mem_right_end {I : Set ℝ} (hI : IsOpenInterval I) {a b : EReal}
    {k x : ℝ} (hk : k ∈ I \ (eIoo (eInf I) a ∪ eIoo b (eSup I))) (hx : x ∈ eIoo b (eSup I)) :
    k ≤ x := by
  have hbx : b < (x : EReal) := (mem_eIoo.mp hx).1
  have hkb : (k : EReal) ≤ b := by
    by_contra! hlt
    exact hk.2 (Or.inr (mem_eIoo.mpr ⟨hlt, coe_lt_eSup_of_mem_isOpen hI.isOpen hk.1⟩))
  exact (EReal.coe_lt_coe_iff.mp (hkb.trans_lt hbx)).le

private lemma midpoint_mem_union_of_le {I₁ I₂ K₁ K₂ : Set ℝ}
    (hI₁ : I₁.OrdConnected) (hI₂ : I₂.OrdConnected) (hK₁ : K₁ ⊆ I₁) (hK₂ : K₂ ⊆ I₂)
    {x k₁ y k₂ : ℝ} (hx : x ∈ I₁) (hk₁ : k₁ ∈ K₁) (hy : y ∈ I₂) (hk₂ : k₂ ∈ K₂)
    (hxk₁ : x ≤ k₁) (hk₂y : k₂ ≤ y) :
    (x + y) / 2 ∈ midpointSet K₁ I₂ ∪ midpointSet I₁ K₂ := by
  rcases le_total (k₁ + k₂) (x + y) with hsum | hsum
  · left
    exact mem_midpointSet.mpr ⟨k₁, hk₁, x + y - k₁,
      hI₂.out (hK₂ hk₂) hy ⟨by linarith, by linarith⟩, by ring⟩
  · right
    exact mem_midpointSet.mpr ⟨x + y - k₂,
      hI₁.out hx (hK₁ hk₁) ⟨by linarith, by linarith⟩, k₂, hk₂, by ring⟩

private lemma isAltFuncEqSolution_of_case3On {I₁ I₂ : Set ℝ} {φ ψ₁ ψ₂ : ℝ → ℝ}
    (h : Case3On I₁ I₂ φ ψ₁ ψ₂) : IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ := by
  rcases case3On_iff.mp h with ⟨l, hψ₂, 𝒰, _, _, _, _, hψ₁, hφ0⟩
  refine isAltFuncEqSolution_iff.mpr fun x hx y hy ↦ ?_
  by_cases hxU : x ∈ ⋃₀ 𝒰
  · rw [hψ₁ x hxU, hψ₂ y hy, sub_self, mul_zero]
  · rw [hφ0 ((x + y) / 2) (mem_midpointSet.mpr ⟨x, ⟨hx, hxU⟩, y, hy, rfl⟩), zero_mul]

/-- **Converse of the derivative classification**: for nonempty open intervals `I₁, I₂ : Set ℝ` and
arbitrary functions `φ, ψ₁, ψ₂ : ℝ → ℝ`, if `DerivCase1`, `DerivCase2`, or `DerivCase3` holds on
`I₁, I₂`, then `(φ, ψ₁, ψ₂)` solves the alternative functional equation on `I₁ × I₂`. -/
theorem thm_main_derivative_converse {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    (hI₂ : IsOpenInterval I₂) {φ ψ₁ ψ₂ : ℝ → ℝ}
    (h : DerivCase1 I₁ I₂ φ ψ₁ ψ₂ ∨ DerivCase2 I₁ I₂ φ ψ₁ ψ₂ ∨ DerivCase3 I₁ I₂ φ ψ₁ ψ₂) :
    IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ := by
  rcases h with h1 | h2 | h3
  · exact (isTrivialAltSolution_iff.mpr (derivCase1_iff.mp h1)).isAltFuncEqSolution
  · rcases derivCase2_iff.mp h2 with ⟨l, ν, a₁, b₁, a₂, b₂, _, _, _, _, _, _,
      _, _, _, _, _, hψU, hψV, hK₁ne, _, _, hK₂ne, _, _, hφ0⟩
    let U₁ : Set ℝ := eIoo (eInf I₁) a₁
    let V₁ : Set ℝ := eIoo b₁ (eSup I₁)
    let K₁ : Set ℝ := I₁ \ (U₁ ∪ V₁)
    let U₂ : Set ℝ := eIoo (eInf I₂) a₂
    let V₂ : Set ℝ := eIoo b₂ (eSup I₂)
    let K₂ : Set ℝ := I₂ \ (U₂ ∪ V₂)
    obtain ⟨k₁, hk₁⟩ := hK₁ne
    obtain ⟨k₂, hk₂⟩ := hK₂ne
    refine isAltFuncEqSolution_iff.mpr fun x hx y hy ↦ ?_
    by_cases hxUV : x ∈ U₁ ∪ V₁
    · by_cases hyUV : y ∈ U₂ ∪ V₂
      · rcases hxUV with hxU₁ | hxV₁ <;> rcases hyUV with hyU₂ | hyV₂
        · rw [(hψU x hxU₁ y hyU₂).1, (hψU x hxU₁ y hyU₂).2, sub_self, mul_zero]
        · have hmid : (x + y) / 2 ∈ midpointSet K₁ I₂ ∪ midpointSet I₁ K₂ :=
            midpoint_mem_union_of_le hI₁.ordConnected hI₂.ordConnected Set.sdiff_subset
              Set.sdiff_subset hx hk₁ hy hk₂ (le_of_mem_left_end_of_mem_diff hI₁ hxU₁ hk₁)
              (le_of_mem_diff_of_mem_right_end hI₂ hk₂ hyV₂)
          rw [hφ0 ((x + y) / 2) hmid, zero_mul]
        · have hmid : (y + x) / 2 ∈ midpointSet K₂ I₁ ∪ midpointSet I₂ K₁ :=
            midpoint_mem_union_of_le hI₂.ordConnected hI₁.ordConnected Set.sdiff_subset
              Set.sdiff_subset hy hk₂ hx hk₁ (le_of_mem_left_end_of_mem_diff hI₂ hyU₂ hk₂)
              (le_of_mem_diff_of_mem_right_end hI₁ hk₁ hxV₁)
          have hmid' : (x + y) / 2 ∈ midpointSet K₁ I₂ ∪ midpointSet I₁ K₂ := by
            simpa only [add_comm y x, midpointSet_comm K₂ I₁, midpointSet_comm I₂ K₁,
              Set.union_comm] using hmid
          rw [hφ0 ((x + y) / 2) hmid', zero_mul]
        · rw [(hψV x hxV₁ y hyV₂).1, (hψV x hxV₁ y hyV₂).2, sub_self, mul_zero]
      · have hmid : (x + y) / 2 ∈ midpointSet K₁ I₂ ∪ midpointSet I₁ K₂ :=
          Or.inr (mem_midpointSet.mpr ⟨x, hx, y, ⟨hy, hyUV⟩, rfl⟩)
        rw [hφ0 ((x + y) / 2) hmid, zero_mul]
    · have hmid : (x + y) / 2 ∈ midpointSet K₁ I₂ ∪ midpointSet I₁ K₂ :=
        Or.inl (mem_midpointSet.mpr ⟨x, ⟨hx, hxUV⟩, y, hy, rfl⟩)
      rw [hφ0 ((x + y) / 2) hmid, zero_mul]
  · rcases measurableCase3_iff.mp (derivCase3_iff.mp h3) with hc3 | hc3
    · exact (isAltFuncEqSolution_of_case3On hc3).symm
    · exact isAltFuncEqSolution_of_case3On hc3

/-- **Complete characterization of derivative solutions**: for nonempty open intervals
`I₁, I₂ : Set ℝ` and functions `φ, ψ₁, ψ₂ : ℝ → ℝ` such that `φ` is an everywhere derivative on
`midpointSet I₁ I₂`, `(φ, ψ₁, ψ₂)` solves the alternative functional equation on `I₁ × I₂` if and
only if `DerivCase1`, `DerivCase2`, or `DerivCase3` holds. -/
theorem thm_main_derivative_iff {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    (hI₂ : IsOpenInterval I₂) {φ ψ₁ ψ₂ : ℝ → ℝ} (hderiv : IsDerivOn φ (midpointSet I₁ I₂)) :
    IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ ↔
      DerivCase1 I₁ I₂ φ ψ₁ ψ₂ ∨ DerivCase2 I₁ I₂ φ ψ₁ ψ₂ ∨ DerivCase3 I₁ I₂ φ ψ₁ ψ₂ :=
  ⟨fun hsol ↦ thm_main_derivative_forward hI₁ hI₂ hsol hderiv,
    thm_main_derivative_converse hI₁ hI₂⟩

/-- **Exclusive characterization of derivative solutions**: for nonempty open intervals
`I₁, I₂ : Set ℝ` and functions `φ, ψ₁, ψ₂ : ℝ → ℝ` such that `φ` is an everywhere derivative on
`midpointSet I₁ I₂`, `(φ, ψ₁, ψ₂)` solves the alternative functional equation on `I₁ × I₂` if and
only if at least one (and, by `derivCase1_disjoint_derivCase2Strict`,
`derivCase1_disjoint_derivCase3Strict`, and `derivCase2Strict_disjoint_derivCase3Strict`, exactly
one) of `DerivCase1`, `DerivCase2Strict`, or `DerivCase3Strict` holds. -/
theorem thm_main_derivative_exclusive_iff {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    (hI₂ : IsOpenInterval I₂) {φ ψ₁ ψ₂ : ℝ → ℝ} (hderiv : IsDerivOn φ (midpointSet I₁ I₂)) :
    IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ ↔
      DerivCase1 I₁ I₂ φ ψ₁ ψ₂ ∨ DerivCase2Strict I₁ I₂ φ ψ₁ ψ₂ ∨
        DerivCase3Strict I₁ I₂ φ ψ₁ ψ₂ := by
  refine ⟨fun hsol ↦ thm_main_derivative_exclusive hI₁ hI₂ hsol hderiv, fun h ↦ ?_⟩
  refine thm_main_derivative_converse hI₁ hI₂ ?_
  rcases h with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl (derivCase2Strict_iff.mp h2).1)
  · refine Or.inr (Or.inr (derivCase3_iff.mpr (measurableCase3_iff.mpr ?_)))
    rcases (derivCase3Strict_iff.mp h3).1 with ⟨hc, _⟩ | ⟨hc, _⟩
    · exact Or.inl hc
    · exact Or.inr hc

/-- **Indexed characterization of derivative solutions**: for nonempty open intervals
`I₁, I₂ : Set ℝ` and functions `φ, ψ₁, ψ₂ : ℝ → ℝ` such that `φ` is an everywhere derivative on
`midpointSet I₁ I₂`, `(φ, ψ₁, ψ₂)` solves the alternative functional equation on `I₁ × I₂` if and
only if `DerivCase1`, `DerivCase2`, or the indexed open-interval decomposition
`Case3OnIndexed I₂ I₁ φ ψ₂ ψ₁ ∨ Case3OnIndexed I₁ I₂ φ ψ₁ ψ₂` holds. -/
theorem thm_main_derivative_indexed_iff {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    (hI₂ : IsOpenInterval I₂) {φ ψ₁ ψ₂ : ℝ → ℝ} (hderiv : IsDerivOn φ (midpointSet I₁ I₂)) :
    IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ ↔
      DerivCase1 I₁ I₂ φ ψ₁ ψ₂ ∨ DerivCase2 I₁ I₂ φ ψ₁ ψ₂ ∨
        (Case3OnIndexed I₂ I₁ φ ψ₂ ψ₁ ∨ Case3OnIndexed I₁ I₂ φ ψ₁ ψ₂) := by
  refine ⟨fun hsol ↦ ?_, fun h ↦ thm_main_derivative_converse hI₁ hI₂ ?_⟩
  · rcases thm_main_derivative_exclusive hI₁ hI₂ hsol hderiv with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl (derivCase2Strict_iff.mp h2).1)
    · rcases derivCase3Strict_iff.mp h3 with ⟨⟨hc3, _⟩ | ⟨hc3, _⟩, u, huJ, hφu⟩
      · exact Or.inr (Or.inr (Or.inl (hc3.to_indexed ⟨u, midpointSet_comm I₁ I₂ ▸ huJ, hφu⟩)))
      · exact Or.inr (Or.inr (Or.inr (hc3.to_indexed ⟨u, huJ, hφu⟩)))
  · rcases h with h1 | h2 | (hc3 | hc3)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (derivCase3_iff.mpr (measurableCase3_iff.mpr (Or.inl hc3.to_case3On))))
    · exact Or.inr (Or.inr (derivCase3_iff.mpr (measurableCase3_iff.mpr (Or.inr hc3.to_case3On))))

/-- **Exclusive indexed characterization of derivative solutions**: for nonempty open intervals
`I₁, I₂ : Set ℝ` and functions `φ, ψ₁, ψ₂ : ℝ → ℝ` such that `φ` is an everywhere derivative on
`midpointSet I₁ I₂`, `(φ, ψ₁, ψ₂)` solves the alternative functional equation on `I₁ × I₂` if and
only if at least one (and, by `derivCase1_disjoint_derivCase2Strict`,
`derivCase1_disjoint_derivCase3IndexedStrict`, and
`derivCase2Strict_disjoint_derivCase3IndexedStrict`, exactly one) of `DerivCase1`,
`DerivCase2Strict`, or `DerivCase3IndexedStrict` holds. -/
theorem thm_main_derivative_indexed_exclusive_iff {I₁ I₂ : Set ℝ} (hI₁ : IsOpenInterval I₁)
    (hI₂ : IsOpenInterval I₂) {φ ψ₁ ψ₂ : ℝ → ℝ} (hderiv : IsDerivOn φ (midpointSet I₁ I₂)) :
    IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ ↔
      DerivCase1 I₁ I₂ φ ψ₁ ψ₂ ∨ DerivCase2Strict I₁ I₂ φ ψ₁ ψ₂ ∨
        DerivCase3IndexedStrict I₁ I₂ φ ψ₁ ψ₂ := by
  refine ⟨fun hsol ↦ ?_, fun h ↦ ?_⟩
  · rcases thm_main_derivative_exclusive hI₁ hI₂ hsol hderiv with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · refine Or.inr (Or.inr (derivCase3IndexedStrict_iff.mpr ?_))
      rcases derivCase3Strict_iff.mp h3 with ⟨⟨hc3, hnc₂⟩ | ⟨hc3, hnc₁⟩, u, huJ, hφu⟩
      · exact ⟨Or.inl ⟨hc3.to_indexed ⟨u, midpointSet_comm I₁ I₂ ▸ huJ, hφu⟩, hnc₂⟩,
          u, huJ, hφu⟩
      · exact ⟨Or.inr ⟨hc3.to_indexed ⟨u, huJ, hφu⟩, hnc₁⟩, u, huJ, hφu⟩
  · refine (thm_main_derivative_exclusive_iff hI₁ hI₂ hderiv).mpr ?_
    rcases h with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (derivCase3Strict_of_indexed h3))

end Papers.arxiv_2508_17118
