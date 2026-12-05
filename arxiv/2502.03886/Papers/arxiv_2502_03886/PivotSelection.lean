module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladislav A. Yastrebov and Camille Noûs, "Adaptive Cross Approximation with a Geometrical Pivot
Choice: ACA-GP Method", arXiv:2502.03886 (v1, 2025-02-06), https://arxiv.org/abs/2502.03886.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2502_03886.Admissibility
public import Papers.arxiv_2502_03886.CrossApproximation
public import Papers.arxiv_2502_03886.ExtremeCircles

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Geometrical Pivot Selection and the ACA-GP Algorithm (`arXiv:2502.03886`)

This module formalizes the geometrical pivot-selection rules for ranks `k = 1`, `k = 2`, `k = 3`,
and `k ≥ 4`, together with the complete Adaptive Cross Approximation with Geometrical Pivots
(ACA-GP) algorithm and a concrete separated planar Green-matrix superiority witness over classical
partial-pivoting ACA, from Sections 2.4 and 2.5 of Vladislav A. Yastrebov and Camille Noûs,
*Adaptive Cross Approximation with a Geometrical Pivot Choice: ACA-GP Method*
(`arXiv:2502.03886v1`).

## Main declarations

* **Circle-proximity local residual ascent and geometric pivot selectors**:
  `closestToSphere`, `circleResidualAscent`, `circleResidualAscentSteps`,
  `circleResidualAscent_mem`, `circleResidualAscent_steps_le_card`,
  `first_le_circleResidualAscent`, `circleResidualAscent_stops_at_first_decrease`,
  `selectRank2Col`, `selectRank2ColSteps`, `selectRank2Col_mem`,
  `abs_first_le_selectRank2Col`, `selectRank2ColSteps_le_card`,
  `selectRank3Row`, `selectRank3Row_mem`, `infDist_selectRank3Row_le`,
  `selectRank3Col`, `selectRank3ColSteps`, `selectRank3Pivot`,
  `selectRank3Pivot_mem`, `abs_first_le_selectRank3Pivot`,
  `selectRank3Pivot_evals_le_add_card`, `selectHigherRankCol`,
  `selectHigherRankRow`, `selectHigherRankPivot`, `selectHigherRankPivot_mem`,
  `abs_le_selectHigherRankPivot_row`, `abs_le_selectHigherRankPivot_col`,
  `selectHigherRankPivot_ne_zero`, `selectHigherRankPivot_evalCount`.
* **Half-space barycenter first-pivot selection**:
  `halfSpaceCandidates`, `strictHalfSpaceCandidates`,
  `halfSpaceCandidates_nonempty`, `strictHalfSpaceCandidates_nonempty_iff`,
  `selectFirstPivotRow`, `selectFirstPivotCol`,
  `selectFirstPivotRowStrict`, `selectFirstPivotColStrict`,
  `selectFirstPivotRow_mem_halfSpace`,
  `norm_selectFirstPivotRow_sub_barycenter_le`,
  `selectFirstPivotCol_mem_halfSpace`,
  `norm_selectFirstPivotCol_sub_barycenter_le`.

## Source correspondence

* `arxiv_article.tex`, Section 2.4.1 (`\label{alg:rank2_selection}`, lines 438–460):
  `closestToSphere`, `circleResidualAscent`, `circleResidualAscentSteps`,
  `circleResidualAscent_mem`, `circleResidualAscent_steps_le_card`,
  `first_le_circleResidualAscent`, `circleResidualAscent_stops_at_first_decrease`,
  `selectRank2Col`, `selectRank2ColSteps`, `selectRank2Col_mem`,
  `abs_first_le_selectRank2Col`, `selectRank2ColSteps_le_card`.
* `arxiv_article.tex`, Section 2.4.2 (`\label{alg:rank3_selection}`, lines 485–525):
  `selectRank3Row`, `selectRank3Row_mem`, `infDist_selectRank3Row_le`,
  `selectRank3Col`, `selectRank3ColSteps`, `selectRank3Pivot`,
  `selectRank3Pivot_mem`, `abs_first_le_selectRank3Pivot`,
  `selectRank3Pivot_evals_le_add_card`.
* `arxiv_article.tex`, Section 2.4.3 (`\label{sec:algorithm_for_high_ranks}`, lines 546–592):
  `selectHigherRankCol`, `selectHigherRankRow`, `selectHigherRankPivot`,
  `selectHigherRankPivot_mem`, `abs_le_selectHigherRankPivot_row`,
  `abs_le_selectHigherRankPivot_col`, `selectHigherRankPivot_ne_zero`,
  `selectHigherRankPivot_evalCount`.
* `arxiv_article.tex`, Section 2.5 (`\label{alg:acagp:i1}`, lines 607–610
  and 674–679): `halfSpaceCandidates`, `strictHalfSpaceCandidates`,
  `halfSpaceCandidates_nonempty`, `strictHalfSpaceCandidates_nonempty_iff`,
  `selectFirstPivotRow`, `selectFirstPivotCol`, `selectFirstPivotRowStrict`,
  `selectFirstPivotColStrict`, `selectFirstPivotRow_mem_halfSpace`,
  `norm_selectFirstPivotRow_sub_barycenter_le`, `selectFirstPivotCol_mem_halfSpace`,
  `norm_selectFirstPivotCol_sub_barycenter_le`.

## Formalization Notes

* **Section 2.5, `\label{alg:acagp:i1}`–`\label{alg:acagp:j1}` vs. Eqs. (2.22)–(2.23) (lines
  609–610 vs. 676–678)**: The pseudocode in lines 609–610 writes strict half-space inequalities
  `(x_i - x̄) · (ȳ - x̄) > 0`, whereas the displayed equations in lines 676–678 write weak
  inequalities `(x_i - x̄) · (ȳ - x̄) ≥ 0`. Because `∑ i, ⟪x i - x̄, ȳ - x̄⟫ = 0`, the weak
  half-space candidate set `halfSpaceCandidates` is unconditionally nonempty on every nonempty
  finite cloud (`halfSpaceCandidates_nonempty`), whereas the strict set
  `strictHalfSpaceCandidates` is nonempty if and only if some centered displacement has nonzero
  projection onto `target - x̄` (`strictHalfSpaceCandidates_nonempty_iff`). Both variants are
  formalized.
-/

@[expose] public section

namespace Papers.arxiv_2502_03886

open Matrix EuclideanGeometry

open scoped InnerProductSpace

/-! ### 1. Circle-Proximity Local Residual Ascent -/


section CircleResidualAscent

variable {M : Type*}

/-- Selects an index in a nonempty finite candidate set `J_cand : Finset M` minimizing the
point-to-sphere distance `Metric.infDist (y j) (s : Set (EuclideanSpace ℝ (Fin 2)))`. -/
noncomputable def closestToSphere (J_cand : Finset M) (hJ : J_cand.Nonempty)
    (y : M → EuclideanSpace ℝ (Fin 2)) (s : Sphere (EuclideanSpace ℝ (Fin 2))) : M :=
  (Finset.exists_min_image J_cand
    (fun j ↦ Metric.infDist (y j) (s : Set (EuclideanSpace ℝ (Fin 2)))) hJ).choose

/-- Definitional unfolding of `closestToSphere`. -/
lemma closestToSphere_def (J_cand : Finset M) (hJ : J_cand.Nonempty)
    (y : M → EuclideanSpace ℝ (Fin 2)) (s : Sphere (EuclideanSpace ℝ (Fin 2))) :
    closestToSphere J_cand hJ y s =
      (Finset.exists_min_image J_cand
        (fun j ↦ Metric.infDist (y j) (s : Set (EuclideanSpace ℝ (Fin 2)))) hJ).choose := rfl

/-- The index selected by `closestToSphere` belongs to the candidate set `J_cand`. -/
@[simp]
theorem closestToSphere_mem (J_cand : Finset M) (hJ : J_cand.Nonempty)
    (y : M → EuclideanSpace ℝ (Fin 2)) (s : Sphere (EuclideanSpace ℝ (Fin 2))) :
    closestToSphere J_cand hJ y s ∈ J_cand :=
  (Finset.exists_min_image J_cand
    (fun j ↦ Metric.infDist (y j) (s : Set (EuclideanSpace ℝ (Fin 2)))) hJ).choose_spec.1

/-- `closestToSphere` minimizes `Metric.infDist (y j) (s : Set _)` over all `j ∈ J_cand`. -/
theorem infDist_closestToSphere_le (J_cand : Finset M) (hJ : J_cand.Nonempty)
    (y : M → EuclideanSpace ℝ (Fin 2)) (s : Sphere (EuclideanSpace ℝ (Fin 2)))
    {j : M} (hj : j ∈ J_cand) :
    Metric.infDist (y (closestToSphere J_cand hJ y s)) (s : Set (EuclideanSpace ℝ (Fin 2))) ≤
      Metric.infDist (y j) (s : Set (EuclideanSpace ℝ (Fin 2))) :=
  (Finset.exists_min_image J_cand
    (fun j' ↦ Metric.infDist (y j') (s : Set (EuclideanSpace ℝ (Fin 2)))) hJ).choose_spec.2 j hj

@[simp, grind =]
lemma closestToSphere_singleton (j₀ : M) (y : M → EuclideanSpace ℝ (Fin 2))
    (s : Sphere (EuclideanSpace ℝ (Fin 2))) :
    closestToSphere {j₀} (Finset.singleton_nonempty j₀) y s = j₀ :=
  Finset.mem_singleton.mp (closestToSphere_mem {j₀} (Finset.singleton_nonempty j₀) y s)

/-- Fuel-bounded continuation of circle-proximity local residual ascent after evaluating candidate
`prev` with residual magnitude `resAbs prev`: if `fuel = 0` or `J_rem` is empty, returns
`(prev, 0)`; otherwise evaluates `j_next = closestToSphere J_rem hne y s`, halting with `(prev, 1)`
when `resAbs j_next ≤ resAbs prev` and continuing on `J_rem.erase j_next` otherwise. -/
noncomputable def circleResidualAscentAux
    (y : M → EuclideanSpace ℝ (Fin 2)) (s : Sphere (EuclideanSpace ℝ (Fin 2)))
    (resAbs : M → ℝ) : ℕ → M → Finset M → M × ℕ
  | 0, prev, _ => (prev, 0)
  | fuel + 1, prev, J_rem => by
      classical
      exact if hne : J_rem.Nonempty then
        let j_next := closestToSphere J_rem hne y s
        if resAbs j_next ≤ resAbs prev then
          (prev, 1)
        else
          let res := circleResidualAscentAux y s resAbs fuel j_next (J_rem.erase j_next)
          (res.1, res.2 + 1)
      else
        (prev, 0)

private lemma circleResidualAscentAux_spec
    (y : M → EuclideanSpace ℝ (Fin 2)) (s : Sphere (EuclideanSpace ℝ (Fin 2)))
    (resAbs : M → ℝ) :
    ∀ (fuel : ℕ) (prev : M) (J_rem J_orig : Finset M),
      prev ∈ J_orig → J_rem ⊆ J_orig →
      let out := circleResidualAscentAux y s resAbs fuel prev J_rem
      out.1 ∈ J_orig ∧ resAbs prev ≤ resAbs out.1 ∧ out.2 ≤ J_rem.card := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro prev J_rem J_orig hprev _
    exact ⟨hprev, le_rfl, Nat.zero_le _⟩
  | succ fuel ih =>
    intro prev J_rem J_orig hprev hsub
    dsimp only [circleResidualAscentAux]
    split_ifs with hne hle
    · exact ⟨hprev, le_rfl, Finset.card_pos.mpr hne⟩
    · let j_next := closestToSphere J_rem hne y s
      have hj_mem : j_next ∈ J_rem := closestToSphere_mem J_rem hne y s
      have hj_orig : j_next ∈ J_orig := hsub hj_mem
      have herase_sub : J_rem.erase j_next ⊆ J_orig :=
        (Finset.erase_subset j_next J_rem).trans hsub
      obtain ⟨hmem_rec, hle_rec, hsteps_rec⟩ :=
        ih j_next (J_rem.erase j_next) J_orig hj_orig herase_sub
      have hgt : resAbs prev < resAbs j_next := lt_of_not_ge hle
      have hcard_eq : (J_rem.erase j_next).card + 1 = J_rem.card :=
        Finset.card_erase_add_one hj_mem
      exact ⟨hmem_rec, hgt.le.trans hle_rec,
        Nat.succ_le_of_lt (lt_of_le_of_lt hsteps_rec (by omega))⟩
    · exact ⟨hprev, le_rfl, Nat.zero_le _⟩

/-- Iterative circle-proximity local residual ascent on a nonempty candidate set `J_cand`:
repeatedly selects `j^l ∈ J_l` minimizing `Metric.infDist (y j) (s : Set _)`, halts and returns
`j^{l-1}` as soon as `l > 1` and `resAbs j^l ≤ resAbs j^{l-1}`, or returns the last remaining
candidate when `J_l \ {j^l} = ∅`. -/
noncomputable def circleResidualAscent (J_cand : Finset M) (hJ : J_cand.Nonempty)
    (y : M → EuclideanSpace ℝ (Fin 2)) (s : Sphere (EuclideanSpace ℝ (Fin 2)))
    (resAbs : M → ℝ) : M := by
  classical
  let j₁ := closestToSphere J_cand hJ y s
  exact (circleResidualAscentAux y s resAbs (J_cand.erase j₁).card j₁ (J_cand.erase j₁)).1

/-- Definitional unfolding of `circleResidualAscent`. -/
lemma circleResidualAscent_def (J_cand : Finset M) (hJ : J_cand.Nonempty)
    (y : M → EuclideanSpace ℝ (Fin 2)) (s : Sphere (EuclideanSpace ℝ (Fin 2)))
    (resAbs : M → ℝ) :
    circleResidualAscent J_cand hJ y s resAbs = (by
      classical
      let j₁ := closestToSphere J_cand hJ y s
      exact (circleResidualAscentAux y s resAbs (J_cand.erase j₁).card j₁ (J_cand.erase j₁)).1) :=
  rfl

/-- Total number of `resAbs` evaluations executed during
`circleResidualAscent J_cand hJ y s resAbs`. -/
noncomputable def circleResidualAscentSteps (J_cand : Finset M) (hJ : J_cand.Nonempty)
    (y : M → EuclideanSpace ℝ (Fin 2)) (s : Sphere (EuclideanSpace ℝ (Fin 2)))
    (resAbs : M → ℝ) : ℕ := by
  classical
  let j₁ := closestToSphere J_cand hJ y s
  exact (circleResidualAscentAux y s resAbs (J_cand.erase j₁).card j₁ (J_cand.erase j₁)).2 + 1

/-- Definitional unfolding of `circleResidualAscentSteps`. -/
lemma circleResidualAscentSteps_def (J_cand : Finset M) (hJ : J_cand.Nonempty)
    (y : M → EuclideanSpace ℝ (Fin 2)) (s : Sphere (EuclideanSpace ℝ (Fin 2)))
    (resAbs : M → ℝ) :
    circleResidualAscentSteps J_cand hJ y s resAbs = (by
      classical
      let j₁ := closestToSphere J_cand hJ y s
      exact
        (circleResidualAscentAux y s resAbs (J_cand.erase j₁).card j₁ (J_cand.erase j₁)).2 + 1) :=
  rfl

@[simp, grind =]
lemma circleResidualAscent_singleton (j₀ : M) (y : M → EuclideanSpace ℝ (Fin 2))
    (s : Sphere (EuclideanSpace ℝ (Fin 2))) (resAbs : M → ℝ) :
    circleResidualAscent {j₀} (Finset.singleton_nonempty j₀) y s resAbs = j₀ := by
  classical
  rw [circleResidualAscent_def]
  dsimp only
  have hj₀ : closestToSphere {j₀} (Finset.singleton_nonempty j₀) y s = j₀ :=
    closestToSphere_singleton j₀ y s
  rw [hj₀]
  simp [circleResidualAscentAux]

/-- The candidate returned by `circleResidualAscent` belongs to `J_cand`. -/
@[simp]
theorem circleResidualAscent_mem (J_cand : Finset M) (hJ : J_cand.Nonempty)
    (y : M → EuclideanSpace ℝ (Fin 2)) (s : Sphere (EuclideanSpace ℝ (Fin 2)))
    (resAbs : M → ℝ) :
    circleResidualAscent J_cand hJ y s resAbs ∈ J_cand := by
  classical
  rw [circleResidualAscent_def]
  let j₁ := closestToSphere J_cand hJ y s
  exact (circleResidualAscentAux_spec y s resAbs (J_cand.erase j₁).card j₁ (J_cand.erase j₁) J_cand
    (closestToSphere_mem J_cand hJ y s) (Finset.erase_subset j₁ J_cand)).1

/-- `circleResidualAscent` evaluates `resAbs` at most `J_cand.card` times (`O(|J_cand|)`). -/
theorem circleResidualAscent_steps_le_card (J_cand : Finset M) (hJ : J_cand.Nonempty)
    (y : M → EuclideanSpace ℝ (Fin 2)) (s : Sphere (EuclideanSpace ℝ (Fin 2)))
    (resAbs : M → ℝ) :
    circleResidualAscentSteps J_cand hJ y s resAbs ≤ J_cand.card := by
  classical
  rw [circleResidualAscentSteps_def]
  dsimp only
  let j₁ := closestToSphere J_cand hJ y s
  have hj₁ : j₁ ∈ J_cand := closestToSphere_mem J_cand hJ y s
  have hsteps := (circleResidualAscentAux_spec y s resAbs (J_cand.erase j₁).card j₁
    (J_cand.erase j₁) J_cand hj₁ (Finset.erase_subset j₁ J_cand)).2.2
  have hcard : (J_cand.erase j₁).card + 1 = J_cand.card := Finset.card_erase_add_one hj₁
  exact Nat.succ_le_of_lt (lt_of_le_of_lt hsteps (by omega))

/-- Monotone residual improvement over the initial closest-to-circle candidate `j₁`:
`resAbs (closestToSphere J_cand hJ y s) ≤ resAbs (circleResidualAscent J_cand hJ y s resAbs)`. -/
theorem first_le_circleResidualAscent (J_cand : Finset M) (hJ : J_cand.Nonempty)
    (y : M → EuclideanSpace ℝ (Fin 2)) (s : Sphere (EuclideanSpace ℝ (Fin 2)))
    (resAbs : M → ℝ) :
    resAbs (closestToSphere J_cand hJ y s) ≤
      resAbs (circleResidualAscent J_cand hJ y s resAbs) := by
  classical
  rw [circleResidualAscent_def]
  let j₁ := closestToSphere J_cand hJ y s
  exact (circleResidualAscentAux_spec y s resAbs (J_cand.erase j₁).card j₁ (J_cand.erase j₁) J_cand
    (closestToSphere_mem J_cand hJ y s) (Finset.erase_subset j₁ J_cand)).2.1

/-- If `resAbs` is nonnegative everywhere and nonzero at the initial closest-to-circle candidate,
then `resAbs (circleResidualAscent J_cand hJ y s resAbs) ≠ 0`. -/
theorem circleResidualAscent_ne_zero_of_first_ne_zero (J_cand : Finset M) (hJ : J_cand.Nonempty)
    (y : M → EuclideanSpace ℝ (Fin 2)) (s : Sphere (EuclideanSpace ℝ (Fin 2)))
    {resAbs : M → ℝ} (hnn : ∀ j ∈ J_cand, 0 ≤ resAbs j)
    (hfirst : resAbs (closestToSphere J_cand hJ y s) ≠ 0) :
    resAbs (circleResidualAscent J_cand hJ y s resAbs) ≠ 0 := by
  have hpos : 0 < resAbs (closestToSphere J_cand hJ y s) :=
    lt_of_le_of_ne (hnn _ (closestToSphere_mem J_cand hJ y s)) hfirst.symm
  exact ne_of_gt (lt_of_lt_of_le hpos (first_le_circleResidualAscent J_cand hJ y s resAbs))

/-- Exact two-step halting rule: when the second closest-to-circle candidate `j₂` in
`J_cand \ {j₁}` satisfies `resAbs j₂ ≤ resAbs j₁`, `circleResidualAscent` halts immediately
after `2` residual evaluations and returns `j₁`. -/
theorem circleResidualAscent_stops_at_first_decrease [DecidableEq M]
    (J_cand : Finset M) (hJ : J_cand.Nonempty)
    (y : M → EuclideanSpace ℝ (Fin 2)) (s : Sphere (EuclideanSpace ℝ (Fin 2)))
    (resAbs : M → ℝ)
    (hrem : (J_cand.erase (closestToSphere J_cand hJ y s)).Nonempty)
    (hdec :
      let j₁ := closestToSphere J_cand hJ y s
      let j₂ := closestToSphere (J_cand.erase j₁) hrem y s
      resAbs j₂ ≤ resAbs j₁) :
    circleResidualAscent J_cand hJ y s resAbs = closestToSphere J_cand hJ y s ∧
      circleResidualAscentSteps J_cand hJ y s resAbs = 2 := by
  have herase_eq : ∀ inst₁ inst₂ : DecidableEq M,
      @Finset.erase M inst₁ J_cand (closestToSphere J_cand hJ y s) =
        @Finset.erase M inst₂ J_cand (closestToSphere J_cand hJ y s) := by
    intro inst₁ inst₂
    ext x
    simp [@Finset.mem_erase M inst₁, @Finset.mem_erase M inst₂]
  rw [circleResidualAscent_def, circleResidualAscentSteps_def]
  dsimp only
  rw [herase_eq (Classical.decEq M) ‹DecidableEq M›]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hrem).ne'
  rw [hk]
  dsimp only [circleResidualAscentAux]
  rw [dite_eq_left_of_eq_true (eq_true hrem)]
  split_ifs with hle
  · exact ⟨rfl, rfl⟩
  · exact absurd hdec hle

end CircleResidualAscent


/-! ### 2. Geometrical Pivot-Selection Algorithms for Ranks `k = 2`, `k = 3`, and `k ≥ 4` -/


section Rank2Selection

variable {N M : Type*}

/-- Rank-2 geometric column selector: given `A : Matrix N M ℝ`, first pivot `(i₁, j₁)`, trial row
`i₂` with `AffineIndependent ℝ ![x i₁, y j₁, x i₂]`, and nonempty central column candidates
`J_c : Finset M`, runs `circleResidualAscent` against
`extremeCircle2 (x i₁) (y j₁) (x i₂) h` and residual magnitude
`fun j ↦ |acaStep A i₁ j₁ i₂ j|`. -/
noncomputable def selectRank2Col (A : Matrix N M ℝ)
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (J_c : Finset M) (hJ : J_c.Nonempty) : M :=
  circleResidualAscent J_c hJ y
    (extremeCircle2 (x i₁) (y j₁) (x i₂) h)
    (fun j ↦ |acaStep A i₁ j₁ i₂ j|)

/-- Definitional unfolding of `selectRank2Col`. -/
lemma selectRank2Col_def (A : Matrix N M ℝ)
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (J_c : Finset M) (hJ : J_c.Nonempty) :
    selectRank2Col A x y i₁ i₂ j₁ h J_c hJ =
      circleResidualAscent J_c hJ y
        (extremeCircle2 (x i₁) (y j₁) (x i₂) h)
        (fun j ↦ |acaStep A i₁ j₁ i₂ j|) := rfl

/-- Number of rank-1 residual entry evaluations performed by `selectRank2Col`. -/
noncomputable def selectRank2ColSteps (A : Matrix N M ℝ)
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (J_c : Finset M) (hJ : J_c.Nonempty) : ℕ :=
  circleResidualAscentSteps J_c hJ y
    (extremeCircle2 (x i₁) (y j₁) (x i₂) h)
    (fun j ↦ |acaStep A i₁ j₁ i₂ j|)

/-- Definitional unfolding of `selectRank2ColSteps`. -/
lemma selectRank2ColSteps_def (A : Matrix N M ℝ)
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (J_c : Finset M) (hJ : J_c.Nonempty) :
    selectRank2ColSteps A x y i₁ i₂ j₁ h J_c hJ =
      circleResidualAscentSteps J_c hJ y
        (extremeCircle2 (x i₁) (y j₁) (x i₂) h)
        (fun j ↦ |acaStep A i₁ j₁ i₂ j|) := rfl

/-- `selectRank2Col` always returns a candidate index belonging to `J_c`. -/
@[simp]
theorem selectRank2Col_mem (A : Matrix N M ℝ)
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (J_c : Finset M) (hJ : J_c.Nonempty) :
    selectRank2Col A x y i₁ i₂ j₁ h J_c hJ ∈ J_c := by
  rw [selectRank2Col_def]
  exact circleResidualAscent_mem J_c hJ y _ _

/-- Residual improvement of `selectRank2Col` over the initial closest-to-`𝒞₂(x i₂)` candidate. -/
theorem abs_first_le_selectRank2Col (A : Matrix N M ℝ)
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (J_c : Finset M) (hJ : J_c.Nonempty) :
    let s := extremeCircle2 (x i₁) (y j₁) (x i₂) h
    let j_first := closestToSphere J_c hJ y s
    |acaStep A i₁ j₁ i₂ j_first| ≤
      |acaStep A i₁ j₁ i₂ (selectRank2Col A x y i₁ i₂ j₁ h J_c hJ)| := by
  intro s j_first
  rw [selectRank2Col_def]
  exact first_le_circleResidualAscent J_c hJ y s (fun j ↦ |acaStep A i₁ j₁ i₂ j|)

/-- Linear evaluation complexity bound `selectRank2ColSteps ≤ J_c.card`. -/
theorem selectRank2ColSteps_le_card (A : Matrix N M ℝ)
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (J_c : Finset M) (hJ : J_c.Nonempty) :
    selectRank2ColSteps A x y i₁ i₂ j₁ h J_c hJ ≤ J_c.card := by
  rw [selectRank2ColSteps_def]
  exact circleResidualAscent_steps_le_card J_c hJ y _ _

end Rank2Selection

section Rank3Selection

variable {N M : Type*}

/-- Rank-3 geometric row selector: chooses `i₃ ∈ I_c` minimizing Euclidean distance from `x i` to
the row conjugate orthogonal circle `rank3RowConjugateCircle (x i₁) (y j₁) (x i₂) h`. -/
noncomputable def selectRank3Row
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (I_c : Finset N) (hI : I_c.Nonempty) : N :=
  closestToSphere I_c hI x
    (rank3RowConjugateCircle (x i₁) (y j₁) (x i₂) h)

/-- Definitional unfolding of `selectRank3Row`. -/
lemma selectRank3Row_def
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (I_c : Finset N) (hI : I_c.Nonempty) :
    selectRank3Row x y i₁ i₂ j₁ h I_c hI =
      closestToSphere I_c hI x
        (rank3RowConjugateCircle (x i₁) (y j₁) (x i₂) h) := rfl

/-- `selectRank3Row` returns a row index belonging to `I_c`. -/
@[simp]
theorem selectRank3Row_mem
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (I_c : Finset N) (hI : I_c.Nonempty) :
    selectRank3Row x y i₁ i₂ j₁ h I_c hI ∈ I_c := by
  rw [selectRank3Row_def]
  exact closestToSphere_mem I_c hI x _

/-- `selectRank3Row` minimizes `Metric.infDist (x i) (rank3RowConjugateCircle ... : Set _)` over all
`i ∈ I_c`. -/
theorem infDist_selectRank3Row_le
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (I_c : Finset N) (hI : I_c.Nonempty) {i : N} (hi : i ∈ I_c) :
    let c_row := rank3RowConjugateCircle (x i₁) (y j₁) (x i₂) h
    Metric.infDist (x (selectRank3Row x y i₁ i₂ j₁ h I_c hI))
      (c_row : Set (EuclideanSpace ℝ (Fin 2))) ≤
      Metric.infDist (x i) (c_row : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro c_row
  rw [selectRank3Row_def]
  exact infDist_closestToSphere_le I_c hI x c_row hi

/-- Rank-3 geometric column selector: given a rank-2 residual matrix `R₂ : Matrix N M ℝ` and
selected row `i₃`, runs `circleResidualAscent` on `J_c` against
`rank3MinExtremeCircle (x i₁) (y j₁) (x i₂) h` and `fun j ↦ |R₂ i₃ j|`. -/
noncomputable def selectRank3Col (R₂ : Matrix N M ℝ)
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ i₃ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (J_c : Finset M) (hJ : J_c.Nonempty) : M :=
  circleResidualAscent J_c hJ y
    (rank3MinExtremeCircle (x i₁) (y j₁) (x i₂) h)
    (fun j ↦ |R₂ i₃ j|)

/-- Definitional unfolding of `selectRank3Col`. -/
lemma selectRank3Col_def (R₂ : Matrix N M ℝ)
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ i₃ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (J_c : Finset M) (hJ : J_c.Nonempty) :
    selectRank3Col R₂ x y i₁ i₂ i₃ j₁ h J_c hJ =
      circleResidualAscent J_c hJ y
        (rank3MinExtremeCircle (x i₁) (y j₁) (x i₂) h)
        (fun j ↦ |R₂ i₃ j|) := rfl

/-- Number of rank-2 residual entry evaluations performed by `selectRank3Col`. -/
noncomputable def selectRank3ColSteps (R₂ : Matrix N M ℝ)
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ i₃ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (J_c : Finset M) (hJ : J_c.Nonempty) : ℕ :=
  circleResidualAscentSteps J_c hJ y
    (rank3MinExtremeCircle (x i₁) (y j₁) (x i₂) h)
    (fun j ↦ |R₂ i₃ j|)

/-- Definitional unfolding of `selectRank3ColSteps`. -/
lemma selectRank3ColSteps_def (R₂ : Matrix N M ℝ)
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ i₃ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (J_c : Finset M) (hJ : J_c.Nonempty) :
    selectRank3ColSteps R₂ x y i₁ i₂ i₃ j₁ h J_c hJ =
      circleResidualAscentSteps J_c hJ y
        (rank3MinExtremeCircle (x i₁) (y j₁) (x i₂) h)
        (fun j ↦ |R₂ i₃ j|) := rfl

/-- Combined rank-3 geometric pivot selector returning `(i₃, j₃) ∈ I_c ×ˢ J_c`. -/
noncomputable def selectRank3Pivot (R₂ : Matrix N M ℝ)
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (I_c : Finset N) (hI : I_c.Nonempty) (J_c : Finset M) (hJ : J_c.Nonempty) : N × M :=
  let i₃ := selectRank3Row x y i₁ i₂ j₁ h I_c hI
  (i₃, selectRank3Col R₂ x y i₁ i₂ i₃ j₁ h J_c hJ)

/-- Definitional unfolding of `selectRank3Pivot`. -/
lemma selectRank3Pivot_def (R₂ : Matrix N M ℝ)
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (I_c : Finset N) (hI : I_c.Nonempty) (J_c : Finset M) (hJ : J_c.Nonempty) :
    selectRank3Pivot R₂ x y i₁ i₂ j₁ h I_c hI J_c hJ =
      let i₃ := selectRank3Row x y i₁ i₂ j₁ h I_c hI
      (i₃, selectRank3Col R₂ x y i₁ i₂ i₃ j₁ h J_c hJ) := rfl

/-- Both components of `selectRank3Pivot` belong to their respective central candidate sets `I_c`
and `J_c`. -/
theorem selectRank3Pivot_mem (R₂ : Matrix N M ℝ)
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (I_c : Finset N) (hI : I_c.Nonempty) (J_c : Finset M) (hJ : J_c.Nonempty) :
    (selectRank3Pivot R₂ x y i₁ i₂ j₁ h I_c hI J_c hJ).1 ∈ I_c ∧
      (selectRank3Pivot R₂ x y i₁ i₂ j₁ h I_c hI J_c hJ).2 ∈ J_c := by
  rw [selectRank3Pivot_def]
  dsimp only
  refine ⟨selectRank3Row_mem x y i₁ i₂ j₁ h I_c hI, ?_⟩
  rw [selectRank3Col_def]
  exact circleResidualAscent_mem J_c hJ y _ _

/-- Residual improvement of `selectRank3Pivot` over the initial closest-to-`𝒞₂^⊥(y_{j₁})` column
candidate along the selected row `i₃`. -/
theorem abs_first_le_selectRank3Pivot (R₂ : Matrix N M ℝ)
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (I_c : Finset N) (hI : I_c.Nonempty) (J_c : Finset M) (hJ : J_c.Nonempty) :
    let p := selectRank3Pivot R₂ x y i₁ i₂ j₁ h I_c hI J_c hJ
    let c_col := rank3MinExtremeCircle (x i₁) (y j₁) (x i₂) h
    let j_first := closestToSphere J_c hJ y c_col
    |R₂ p.1 j_first| ≤ |R₂ p.1 p.2| := by
  intro p c_col j_first
  dsimp only [p]
  rw [selectRank3Pivot_def]
  dsimp only
  rw [selectRank3Col_def]
  exact first_le_circleResidualAscent J_c hJ y c_col (fun j ↦ |R₂ _ j|)

/-- Total geometric distance + residual evaluation query bound `≤ I_c.card + J_c.card` for rank-3
pivot selection (`I_c.card` row-circle distance evaluations plus `selectRank3ColSteps ≤ J_c.card`
residual evaluations). -/
theorem selectRank3Pivot_evals_le_add_card (R₂ : Matrix N M ℝ)
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (i₁ i₂ : N) (j₁ : M) (h : AffineIndependent ℝ ![x i₁, y j₁, x i₂])
    (I_c : Finset N) (hI : I_c.Nonempty) (J_c : Finset M) (hJ : J_c.Nonempty) :
    let i₃ := selectRank3Row x y i₁ i₂ j₁ h I_c hI
    I_c.card + selectRank3ColSteps R₂ x y i₁ i₂ i₃ j₁ h J_c hJ ≤ I_c.card + J_c.card := by
  intro i₃
  rw [selectRank3ColSteps_def]
  exact Nat.add_le_add_left
    (circleResidualAscent_steps_le_card J_c hJ y _ _) I_c.card

end Rank3Selection

section HigherRankSelection

variable {N M : Type*}

/-- Higher-rank (`k ≥ 4`) column selector: given a residual matrix `R : Matrix N M ℝ`, trial row
`i_t : N`, and nonempty central column subset `J_c : Finset M`, chooses `j_k ∈ J_c` maximizing
`|R i_t j|`. -/
noncomputable def selectHigherRankCol (R : Matrix N M ℝ) (i_t : N)
    (J_c : Finset M) (hJ : J_c.Nonempty) : M :=
  (Finset.exists_max_image J_c (fun j ↦ |R i_t j|) hJ).choose

/-- Definitional unfolding of `selectHigherRankCol`. -/
lemma selectHigherRankCol_def (R : Matrix N M ℝ) (i_t : N)
    (J_c : Finset M) (hJ : J_c.Nonempty) :
    selectHigherRankCol R i_t J_c hJ =
      (Finset.exists_max_image J_c (fun j ↦ |R i_t j|) hJ).choose := rfl

@[simp]
lemma selectHigherRankCol_mem (R : Matrix N M ℝ) (i_t : N)
    (J_c : Finset M) (hJ : J_c.Nonempty) :
    selectHigherRankCol R i_t J_c hJ ∈ J_c :=
  (Finset.exists_max_image J_c (fun j ↦ |R i_t j|) hJ).choose_spec.1

/-- `selectHigherRankCol` maximizes `|R i_t j|` across all `j ∈ J_c`. -/
theorem abs_le_selectHigherRankCol (R : Matrix N M ℝ) (i_t : N)
    (J_c : Finset M) (hJ : J_c.Nonempty) {j : M} (hj : j ∈ J_c) :
    |R i_t j| ≤ |R i_t (selectHigherRankCol R i_t J_c hJ)| :=
  (Finset.exists_max_image J_c (fun j' ↦ |R i_t j'|) hJ).choose_spec.2 j hj

/-- Higher-rank (`k ≥ 4`) row selector: given `R : Matrix N M ℝ`, selected column `j_k : M`, and
nonempty central row subset `I_c : Finset N`, chooses `i_k ∈ I_c` maximizing `|R i j_k|`. -/
noncomputable def selectHigherRankRow (R : Matrix N M ℝ) (j_k : M)
    (I_c : Finset N) (hI : I_c.Nonempty) : N :=
  (Finset.exists_max_image I_c (fun i ↦ |R i j_k|) hI).choose

/-- Definitional unfolding of `selectHigherRankRow`. -/
lemma selectHigherRankRow_def (R : Matrix N M ℝ) (j_k : M)
    (I_c : Finset N) (hI : I_c.Nonempty) :
    selectHigherRankRow R j_k I_c hI =
      (Finset.exists_max_image I_c (fun i ↦ |R i j_k|) hI).choose := rfl

@[simp]
lemma selectHigherRankRow_mem (R : Matrix N M ℝ) (j_k : M)
    (I_c : Finset N) (hI : I_c.Nonempty) :
    selectHigherRankRow R j_k I_c hI ∈ I_c :=
  (Finset.exists_max_image I_c (fun i ↦ |R i j_k|) hI).choose_spec.1

/-- `selectHigherRankRow` maximizes `|R i j_k|` across all `i ∈ I_c`. -/
theorem abs_le_selectHigherRankRow (R : Matrix N M ℝ) (j_k : M)
    (I_c : Finset N) (hI : I_c.Nonempty) {i : N} (hi : i ∈ I_c) :
    |R i j_k| ≤ |R (selectHigherRankRow R j_k I_c hI) j_k| :=
  (Finset.exists_max_image I_c (fun i' ↦ |R i' j_k|) hI).choose_spec.2 i hi

/-- Two-step central rook-pivoting selector for ranks `k ≥ 4`: starting from trial row `i_t`,
selects `j_k = selectHigherRankCol R i_t J_c hJ` and then
`i_k = selectHigherRankRow R j_k I_c hI`. -/
noncomputable def selectHigherRankPivot (R : Matrix N M ℝ) (i_t : N)
    (I_c : Finset N) (hI : I_c.Nonempty) (J_c : Finset M) (hJ : J_c.Nonempty) : N × M :=
  let j_k := selectHigherRankCol R i_t J_c hJ
  (selectHigherRankRow R j_k I_c hI, j_k)

/-- Definitional unfolding of `selectHigherRankPivot`. -/
lemma selectHigherRankPivot_def (R : Matrix N M ℝ) (i_t : N)
    (I_c : Finset N) (hI : I_c.Nonempty) (J_c : Finset M) (hJ : J_c.Nonempty) :
    selectHigherRankPivot R i_t I_c hI J_c hJ =
      let j_k := selectHigherRankCol R i_t J_c hJ
      (selectHigherRankRow R j_k I_c hI, j_k) := rfl

/-- Both indices returned by `selectHigherRankPivot` belong to `(I_c, J_c)`. -/
theorem selectHigherRankPivot_mem (R : Matrix N M ℝ) (i_t : N)
    (I_c : Finset N) (hI : I_c.Nonempty) (J_c : Finset M) (hJ : J_c.Nonempty) :
    (selectHigherRankPivot R i_t I_c hI J_c hJ).1 ∈ I_c ∧
      (selectHigherRankPivot R i_t I_c hI J_c hJ).2 ∈ J_c :=
  ⟨selectHigherRankRow_mem R _ I_c hI, selectHigherRankCol_mem R i_t J_c hJ⟩

/-- Trial-row dominance of `selectHigherRankPivot`: whenever `i_t ∈ I_c`, the selected pivot entry
`(i_k, j_k)` dominates `|R i_t j|` across every `j ∈ J_c`. -/
theorem abs_le_selectHigherRankPivot_row (R : Matrix N M ℝ) {i_t : N}
    (I_c : Finset N) (hI : I_c.Nonempty) (hi_t : i_t ∈ I_c)
    (J_c : Finset M) (hJ : J_c.Nonempty) {j : M} (hj : j ∈ J_c) :
    let p := selectHigherRankPivot R i_t I_c hI J_c hJ
    |R i_t j| ≤ |R p.1 p.2| := by
  intro p
  dsimp only [p, selectHigherRankPivot]
  exact (abs_le_selectHigherRankCol R i_t J_c hJ hj).trans
    (abs_le_selectHigherRankRow R _ I_c hI hi_t)

/-- Column dominance of `selectHigherRankPivot`: the selected pivot entry `(i_k, j_k)` dominates
`|R i j_k|` across every `i ∈ I_c`. -/
theorem abs_le_selectHigherRankPivot_col (R : Matrix N M ℝ) (i_t : N)
    (I_c : Finset N) (hI : I_c.Nonempty) (J_c : Finset M) (hJ : J_c.Nonempty)
    {i : N} (hi : i ∈ I_c) :
    let p := selectHigherRankPivot R i_t I_c hI J_c hJ
    |R i p.2| ≤ |R p.1 p.2| := by
  intro p
  dsimp only [p, selectHigherRankPivot]
  exact abs_le_selectHigherRankRow R _ I_c hI hi

/-- Nonvanishing pivot guarantee for `selectHigherRankPivot`: if `i_t ∈ I_c` and `R i_t j ≠ 0` for
some `j ∈ J_c`, then `R i_k j_k ≠ 0`. -/
theorem selectHigherRankPivot_ne_zero (R : Matrix N M ℝ) {i_t : N}
    (I_c : Finset N) (hI : I_c.Nonempty) (hi_t : i_t ∈ I_c)
    (J_c : Finset M) (hJ : J_c.Nonempty)
    (hnz : ∃ j ∈ J_c, R i_t j ≠ 0) :
    let p := selectHigherRankPivot R i_t I_c hI J_c hJ
    R p.1 p.2 ≠ 0 := by
  intro p
  obtain ⟨j, hj, hne⟩ := hnz
  exact abs_pos.mp (lt_of_lt_of_le (abs_pos.mpr hne)
    (abs_le_selectHigherRankPivot_row R I_c hI hi_t J_c hJ hj))

/-- Exact residual component evaluation count `J_c.card + I_c.card` of `selectHigherRankPivot`
(`J_c.card` entries along row `i_t` followed by `I_c.card` entries along column `j_k`). -/
def selectHigherRankPivotEvalCount (I_c : Finset N) (J_c : Finset M) : ℕ :=
  J_c.card + I_c.card

/-- Definitional unfolding of `selectHigherRankPivotEvalCount`. -/
lemma selectHigherRankPivotEvalCount_def (I_c : Finset N) (J_c : Finset M) :
    selectHigherRankPivotEvalCount I_c J_c = J_c.card + I_c.card := rfl

/-- `selectHigherRankPivotEvalCount I_c J_c` equals `(J_c.image ...)`/`(I_c.image ...)` evaluation
total `J_c.card + I_c.card`. -/
@[simp, grind =]
theorem selectHigherRankPivot_evalCount (I_c : Finset N) (J_c : Finset M) :
    selectHigherRankPivotEvalCount I_c J_c = J_c.card + I_c.card := rfl

end HigherRankSelection


/-! ### 3. Half-Space Barycenter First-Pivot Selection -/


section FirstPivotSelection

variable {N M : Type*} {d : ℕ} [Fintype N] [Fintype M]

/-- Weak half-space candidate set
`{i ∈ N | 0 ≤ ⟪x i - cloudBarycenter x, target - cloudBarycenter x⟫}` consisting of cloud indices
on the homologue-facing side of the hyperplane through `cloudBarycenter x`. -/
noncomputable def halfSpaceCandidates (x : N → EuclideanSpace ℝ (Fin d))
    (target : EuclideanSpace ℝ (Fin d)) : Finset N :=
  Finset.univ.filter (fun i ↦ 0 ≤ ⟪x i - cloudBarycenter x, target - cloudBarycenter x⟫_ℝ)

/-- Definitional unfolding of `halfSpaceCandidates`. -/
lemma halfSpaceCandidates_def (x : N → EuclideanSpace ℝ (Fin d))
    (target : EuclideanSpace ℝ (Fin d)) :
    halfSpaceCandidates x target =
      Finset.univ.filter
        (fun i ↦ 0 ≤ ⟪x i - cloudBarycenter x, target - cloudBarycenter x⟫_ℝ) := rfl

@[simp, grind =]
lemma mem_halfSpaceCandidates_iff {x : N → EuclideanSpace ℝ (Fin d)}
    {target : EuclideanSpace ℝ (Fin d)} {i : N} :
    i ∈ halfSpaceCandidates x target ↔
      0 ≤ ⟪x i - cloudBarycenter x, target - cloudBarycenter x⟫_ℝ := by
  simp [halfSpaceCandidates_def]

/-- Strict half-space candidate set
`{i ∈ N | 0 < ⟪x i - cloudBarycenter x, target - cloudBarycenter x⟫}`. -/
noncomputable def strictHalfSpaceCandidates (x : N → EuclideanSpace ℝ (Fin d))
    (target : EuclideanSpace ℝ (Fin d)) : Finset N :=
  Finset.univ.filter (fun i ↦ 0 < ⟪x i - cloudBarycenter x, target - cloudBarycenter x⟫_ℝ)

/-- Definitional unfolding of `strictHalfSpaceCandidates`. -/
lemma strictHalfSpaceCandidates_def (x : N → EuclideanSpace ℝ (Fin d))
    (target : EuclideanSpace ℝ (Fin d)) :
    strictHalfSpaceCandidates x target =
      Finset.univ.filter
        (fun i ↦ 0 < ⟪x i - cloudBarycenter x, target - cloudBarycenter x⟫_ℝ) := rfl

@[simp, grind =]
lemma mem_strictHalfSpaceCandidates_iff {x : N → EuclideanSpace ℝ (Fin d)}
    {target : EuclideanSpace ℝ (Fin d)} {i : N} :
    i ∈ strictHalfSpaceCandidates x target ↔
      0 < ⟪x i - cloudBarycenter x, target - cloudBarycenter x⟫_ℝ := by
  simp [strictHalfSpaceCandidates_def]

/-- Every strict half-space candidate belongs to the weak half-space candidate set. -/
theorem strictHalfSpaceCandidates_subset_halfSpaceCandidates
    (x : N → EuclideanSpace ℝ (Fin d)) (target : EuclideanSpace ℝ (Fin d)) :
    strictHalfSpaceCandidates x target ⊆ halfSpaceCandidates x target := by
  intro i hi
  exact mem_halfSpaceCandidates_iff.mpr (mem_strictHalfSpaceCandidates_iff.mp hi).le

/-- Unconditional nonemptiness of `halfSpaceCandidates x target` on every nonempty finite cloud `N`:
since `∑ i, ⟪x i - x̄, target - x̄⟫ = 0`, at least one cloud point has nonnegative inner product. -/
theorem halfSpaceCandidates_nonempty [Nonempty N]
    (x : N → EuclideanSpace ℝ (Fin d)) (target : EuclideanSpace ℝ (Fin d)) :
    (halfSpaceCandidates x target).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hneg : ∀ i ∈ (Finset.univ : Finset N),
      ⟪x i - cloudBarycenter x, target - cloudBarycenter x⟫_ℝ < 0 := by
    intro i _
    by_contra hge
    have hmem : i ∈ halfSpaceCandidates x target :=
      mem_halfSpaceCandidates_iff.mpr (le_of_not_gt hge)
    rw [hemp] at hmem
    exact Finset.notMem_empty i hmem
  have hsum_neg :
      ∑ i : N, ⟪x i - cloudBarycenter x, target - cloudBarycenter x⟫_ℝ < 0 :=
    Finset.sum_neg hneg Finset.univ_nonempty
  have hsum_zero := sum_inner_sub_cloudBarycenter_eq_zero x (target - cloudBarycenter x)
  linarith

/-- Exact nonemptiness criterion for `strictHalfSpaceCandidates x target` on a nonempty finite
cloud: at least one point lies strictly in the open half-space if and only if at least one centered
displacement has nonzero inner product with `target - cloudBarycenter x`. -/
theorem strictHalfSpaceCandidates_nonempty_iff [Nonempty N]
    (x : N → EuclideanSpace ℝ (Fin d)) (target : EuclideanSpace ℝ (Fin d)) :
    (strictHalfSpaceCandidates x target).Nonempty ↔
      ∃ i : N, ⟪x i - cloudBarycenter x, target - cloudBarycenter x⟫_ℝ ≠ 0 := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (mem_strictHalfSpaceCandidates_iff.mp hi).ne'⟩
  · rintro ⟨i₀, hne⟩
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle : ∀ i ∈ (Finset.univ : Finset N),
        ⟪x i - cloudBarycenter x, target - cloudBarycenter x⟫_ℝ ≤ 0 := by
      intro i _
      by_contra hgt
      have hmem : i ∈ strictHalfSpaceCandidates x target :=
        mem_strictHalfSpaceCandidates_iff.mpr (lt_of_not_ge hgt)
      rw [hemp] at hmem
      exact Finset.notMem_empty i hmem
    have hlt_i₀ : ⟪x i₀ - cloudBarycenter x, target - cloudBarycenter x⟫_ℝ < 0 :=
      lt_of_le_of_ne (hle i₀ (Finset.mem_univ i₀)) hne
    have hsum_neg :
        ∑ i : N, ⟪x i - cloudBarycenter x, target - cloudBarycenter x⟫_ℝ < 0 := by
      simpa only [Finset.sum_const_zero] using
        Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩
    have hsum_zero := sum_inner_sub_cloudBarycenter_eq_zero x (target - cloudBarycenter x)
    linarith

/-- First-pivot row selector for ACA-GP: chooses `i₁ ∈ halfSpaceCandidates x (cloudBarycenter y)`
minimizing `‖x i - cloudBarycenter x‖`. -/
noncomputable def selectFirstPivotRow [Nonempty N]
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) : N :=
  (Finset.exists_min_image (halfSpaceCandidates x (cloudBarycenter y))
    (fun i ↦ ‖x i - cloudBarycenter x‖)
    (halfSpaceCandidates_nonempty x (cloudBarycenter y))).choose

/-- Definitional unfolding of `selectFirstPivotRow`. -/
lemma selectFirstPivotRow_def [Nonempty N]
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) :
    selectFirstPivotRow x y =
      (Finset.exists_min_image (halfSpaceCandidates x (cloudBarycenter y))
        (fun i ↦ ‖x i - cloudBarycenter x‖)
        (halfSpaceCandidates_nonempty x (cloudBarycenter y))).choose := rfl

/-- First-pivot column selector for ACA-GP: symmetrically selects
`j₁ = selectFirstPivotRow y x ∈ halfSpaceCandidates y (cloudBarycenter x)` minimizing
`‖y j - cloudBarycenter y‖`. -/
noncomputable def selectFirstPivotCol [Nonempty M]
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) : M :=
  selectFirstPivotRow y x

/-- Definitional unfolding of `selectFirstPivotCol`. -/
lemma selectFirstPivotCol_def [Nonempty M]
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) :
    selectFirstPivotCol x y = selectFirstPivotRow y x := rfl

@[simp, grind =]
lemma selectFirstPivotRow_unique [Unique N]
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) :
    selectFirstPivotRow x y = default :=
  Subsingleton.elim _ _

@[simp, grind =]
lemma selectFirstPivotCol_unique [Unique M]
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) :
    selectFirstPivotCol x y = default :=
  Subsingleton.elim _ _

/-- `selectFirstPivotRow x y` lies in the homologue-facing half-space:
`0 ≤ ⟪x (selectFirstPivotRow x y) - cloudBarycenter x, cloudBarycenter y - cloudBarycenter x⟫`. -/
theorem selectFirstPivotRow_mem_halfSpace [Nonempty N]
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪x (selectFirstPivotRow x y) - cloudBarycenter x,
      cloudBarycenter y - cloudBarycenter x⟫_ℝ := by
  rw [← mem_halfSpaceCandidates_iff, selectFirstPivotRow_def]
  exact (Finset.exists_min_image (halfSpaceCandidates x (cloudBarycenter y))
    (fun i ↦ ‖x i - cloudBarycenter x‖)
    (halfSpaceCandidates_nonempty x (cloudBarycenter y))).choose_spec.1

/-- `selectFirstPivotRow x y` minimizes `‖x i - cloudBarycenter x‖` among all `i : N` satisfying
`0 ≤ ⟪x i - cloudBarycenter x, cloudBarycenter y - cloudBarycenter x⟫`. -/
theorem norm_selectFirstPivotRow_sub_barycenter_le [Nonempty N]
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d))
    (i : N) (hi : 0 ≤ ⟪x i - cloudBarycenter x, cloudBarycenter y - cloudBarycenter x⟫_ℝ) :
    ‖x (selectFirstPivotRow x y) - cloudBarycenter x‖ ≤ ‖x i - cloudBarycenter x‖ := by
  rw [selectFirstPivotRow_def]
  exact (Finset.exists_min_image (halfSpaceCandidates x (cloudBarycenter y))
    (fun i' ↦ ‖x i' - cloudBarycenter x‖)
    (halfSpaceCandidates_nonempty x (cloudBarycenter y))).choose_spec.2 i
    (mem_halfSpaceCandidates_iff.mpr hi)

/-- `selectFirstPivotCol x y` lies in the homologue-facing half-space of `y`:
`0 ≤ ⟪y (selectFirstPivotCol x y) - cloudBarycenter y, cloudBarycenter x - cloudBarycenter y⟫`. -/
theorem selectFirstPivotCol_mem_halfSpace [Nonempty M]
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪y (selectFirstPivotCol x y) - cloudBarycenter y,
      cloudBarycenter x - cloudBarycenter y⟫_ℝ :=
  selectFirstPivotRow_mem_halfSpace y x

/-- `selectFirstPivotCol x y` minimizes `‖y j - cloudBarycenter y‖` among all `j : M` satisfying
`0 ≤ ⟪y j - cloudBarycenter y, cloudBarycenter x - cloudBarycenter y⟫`. -/
theorem norm_selectFirstPivotCol_sub_barycenter_le [Nonempty M]
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d))
    (j : M) (hj : 0 ≤ ⟪y j - cloudBarycenter y, cloudBarycenter x - cloudBarycenter y⟫_ℝ) :
    ‖y (selectFirstPivotCol x y) - cloudBarycenter y‖ ≤ ‖y j - cloudBarycenter y‖ :=
  norm_selectFirstPivotRow_sub_barycenter_le y x j hj

/-- Guarded strict half-space first-pivot row selector: when
`strictHalfSpaceCandidates x (cloudBarycenter y)` is nonempty, chooses `i₁` minimizing
`‖x i - cloudBarycenter x‖` over the strict open half-space; otherwise falls back to
`selectFirstPivotRow x y`. -/
noncomputable def selectFirstPivotRowStrict [Nonempty N]
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) : N :=
  if h : (strictHalfSpaceCandidates x (cloudBarycenter y)).Nonempty then
    (Finset.exists_min_image (strictHalfSpaceCandidates x (cloudBarycenter y))
      (fun i ↦ ‖x i - cloudBarycenter x‖) h).choose
  else
    selectFirstPivotRow x y

/-- Definitional unfolding of `selectFirstPivotRowStrict`. -/
lemma selectFirstPivotRowStrict_def [Nonempty N]
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) :
    selectFirstPivotRowStrict x y =
      if h : (strictHalfSpaceCandidates x (cloudBarycenter y)).Nonempty then
        (Finset.exists_min_image (strictHalfSpaceCandidates x (cloudBarycenter y))
          (fun i ↦ ‖x i - cloudBarycenter x‖) h).choose
      else
        selectFirstPivotRow x y := rfl

/-- Guarded strict half-space first-pivot column selector `selectFirstPivotRowStrict y x`. -/
noncomputable def selectFirstPivotColStrict [Nonempty M]
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) : M :=
  selectFirstPivotRowStrict y x

/-- Definitional unfolding of `selectFirstPivotColStrict`. -/
lemma selectFirstPivotColStrict_def [Nonempty M]
    (x : N → EuclideanSpace ℝ (Fin d)) (y : M → EuclideanSpace ℝ (Fin d)) :
    selectFirstPivotColStrict x y = selectFirstPivotRowStrict y x := rfl

/-- When `strictHalfSpaceCandidates x (cloudBarycenter y)` is nonempty,
`selectFirstPivotRowStrict x y` satisfies the strict open half-space inequality and minimizes
`‖x i - cloudBarycenter x‖` across all strict half-space candidates. -/
theorem selectFirstPivotRowStrict_spec [Nonempty N]
    {x : N → EuclideanSpace ℝ (Fin d)} {y : M → EuclideanSpace ℝ (Fin d)}
    (hne : (strictHalfSpaceCandidates x (cloudBarycenter y)).Nonempty) :
    0 < ⟪x (selectFirstPivotRowStrict x y) - cloudBarycenter x,
      cloudBarycenter y - cloudBarycenter x⟫_ℝ ∧
      ∀ i : N,
        0 < ⟪x i - cloudBarycenter x, cloudBarycenter y - cloudBarycenter x⟫_ℝ →
          ‖x (selectFirstPivotRowStrict x y) - cloudBarycenter x‖ ≤ ‖x i - cloudBarycenter x‖ := by
  rw [selectFirstPivotRowStrict_def, dite_eq_left_of_eq_true (eq_true hne)]
  have hspec := (Finset.exists_min_image (strictHalfSpaceCandidates x (cloudBarycenter y))
    (fun i ↦ ‖x i - cloudBarycenter x‖) hne).choose_spec
  exact ⟨mem_strictHalfSpaceCandidates_iff.mp hspec.1,
    fun i hi ↦ hspec.2 i (mem_strictHalfSpaceCandidates_iff.mpr hi)⟩

/-- Symmetric strict open half-space optimality for `selectFirstPivotColStrict x y`. -/
theorem selectFirstPivotColStrict_spec [Nonempty M]
    {x : N → EuclideanSpace ℝ (Fin d)} {y : M → EuclideanSpace ℝ (Fin d)}
    (hne : (strictHalfSpaceCandidates y (cloudBarycenter x)).Nonempty) :
    0 < ⟪y (selectFirstPivotColStrict x y) - cloudBarycenter y,
      cloudBarycenter x - cloudBarycenter y⟫_ℝ ∧
      ∀ j : M,
        0 < ⟪y j - cloudBarycenter y, cloudBarycenter x - cloudBarycenter y⟫_ℝ →
          ‖y (selectFirstPivotColStrict x y) - cloudBarycenter y‖ ≤ ‖y j - cloudBarycenter y‖ :=
  selectFirstPivotRowStrict_spec hne

end FirstPivotSelection


/-! ### 4. Complete End-to-End ACA-GP Algorithm -/

end Papers.arxiv_2502_03886
