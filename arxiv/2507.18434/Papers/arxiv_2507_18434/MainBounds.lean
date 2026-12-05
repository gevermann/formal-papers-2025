module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Guessing
   sequences of eigenvectors for LMPs defining spectrahedral relaxations of Eulerian rigidly
   convex sets", arXiv:2507.18434v1, https://arxiv.org/abs/2507.18434. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18434.AsymptoticExplosion
public import Papers.arxiv_2507_18434.PreviousBoundLinearization
public import Papers.arxiv_2507_18434.StructuredBoundLinearization

/-!
# Headline Root Bounds and Exponential Asymptotic Improvement

End-to-end assembly of the main results of Alejandro González Nevado, *Guessing sequences of
eigenvectors for LMPs defining spectrahedral relaxations of Eulerian rigidly convex sets*
(`arXiv:2507.18434v1`), proved entirely under standard Lean axioms.

## Main declarations

* **Previous optimal-parameter root bounds** (`2 ≤ n`):
  `neg_prevD_div_prevN_prevOptY_le_rightmostEulerianRoot`,
  `prevMultBound_le_abs_leftmostEulerianRoot`.
* **New structured-vector suboptimal-parameter root bounds** (`1 ≤ m`):
  `neg_newD_div_newN_suboptY_le_rightmostEulerianRoot`,
  `newMultBound_le_abs_leftmostEulerianRoot`.
* **Combined headline theorem**:
  `exponential_improvement_eulerian_root_bounds`.

## Source correspondence

* `main.tex:475–484` (Section 9, Lemma 9.1 and vanishing-improvement comparison):
  `neg_prevD_div_prevN_prevOptY_le_rightmostEulerianRoot`,
  `prevMultBound_le_abs_leftmostEulerianRoot`.
* `main.tex:605–680` (Sections 12–14, Propositions 12.1 & 13.1, Lemma 13.2, Corollary 14.1):
  `neg_newD_div_newN_suboptY_le_rightmostEulerianRoot`,
  `newMultBound_le_abs_leftmostEulerianRoot`,
  `exponential_improvement_eulerian_root_bounds`.

## Formalization Notes

None in this assembly module; see `README.md#formalization-notes` for the two source discrepancies
recorded with compiling counterexamples in `RelaxationAndLForms.lean` and
`StructuredBoundLinearization.lean`.
-/

public section

namespace Papers.arxiv_2507_18434

/-! ### End-to-End Root Bounds for the Previous and Structured Linearizations -/

/-- **Lemma 9.1 (rightmost-root bound at the optimal parameter)**: for every `2 ≤ n`, the
linearization of the diagonal Eulerian spectrahedral relaxation by `prevGuessVector n (prevOptY n)`
yields `-(prevD n (prevOptY n) / prevN n (prevOptY n)) ≤ rightmostEulerianRoot n`. -/
theorem neg_prevD_div_prevN_prevOptY_le_rightmostEulerianRoot {n : ℕ} (hn : 2 ≤ n) :
    -(prevD n (prevOptY n) / prevN n (prevOptY n)) ≤ rightmostEulerianRoot n :=
  neg_prevD_div_prevN_le_rightmostEulerianRoot (by omega) (prevN_prevOptY_pos hn)

/-- **Lemma 9.1 (leftmost-root magnitude lower bound at the optimal parameter)**: for every `2 ≤ n`,
`prevMultBound n ≤ |leftmostEulerianRoot n|`. -/
theorem prevMultBound_le_abs_leftmostEulerianRoot {n : ℕ} (hn : 2 ≤ n) :
    prevMultBound n ≤ |leftmostEulerianRoot n| := by
  rw [prevMultBound_apply]
  exact prevN_div_prevD_le_abs_leftmostEulerianRoot (by omega) (prevN_prevOptY_pos hn)

/-- **Propositions 12.1 and 13.1 (rightmost-root bound at `suboptY`)**: for every `1 ≤ m`,
linearizing the diagonal Eulerian spectrahedral relaxation of degree `2 * m` by
`structuredGuessVector m (suboptY m)` yields
`-(newD m (suboptY m) / newN m (suboptY m)) ≤ rightmostEulerianRoot (2 * m)`. -/
theorem neg_newD_div_newN_suboptY_le_rightmostEulerianRoot {m : ℕ} (hm : 1 ≤ m) :
    -(newD m (suboptY m) / newN m (suboptY m)) ≤ rightmostEulerianRoot (2 * m) :=
  neg_newD_div_newN_le_rightmostEulerianRoot hm (newN_suboptY_pos hm)

/-- **Propositions 12.1 and 13.1 (leftmost-root magnitude lower bound at `suboptY`)**: for every
`1 ≤ m`, `newMultBound m ≤ |leftmostEulerianRoot (2 * m)|`. -/
theorem newMultBound_le_abs_leftmostEulerianRoot {m : ℕ} (hm : 1 ≤ m) :
    newMultBound m ≤ |leftmostEulerianRoot (2 * m)| := by
  rw [newMultBound_apply]
  exact newN_div_newD_le_abs_leftmostEulerianRoot hm (newN_suboptY_pos hm)

/-- **Main Theorem of `arXiv:2507.18434v1` (Propositions 12.1 & 13.1, Lemma 13.2, Corollary 14.1,
and Section 9 comparison)**:
1. Every univariate spectrahedral bound (`2 ≤ n`), previous multivariate bound (`2 ≤ n`), and
   new structured even-degree multivariate bound (`1 ≤ m`) is a valid lower bound on
   `|leftmostEulerianRoot|`.
2. While the previous bound improves on the univariate bound only by an exponentially decaying gap
   `(1 / 2) * (3 / 4)^n → 0`, the structured dyadic guess vector achieves an asymptotically
   equivalent gap `(3 / 8) * (9 / 8)^m`, which diverges exponentially to `+∞`. -/
theorem exponential_improvement_eulerian_root_bounds :
    (∀ n : ℕ, 2 ≤ n → univariateRelaxationBound n ≤ |leftmostEulerianRoot n|) ∧
      (∀ n : ℕ, 2 ≤ n → prevMultBound n ≤ |leftmostEulerianRoot n|) ∧
      (∀ m : ℕ, 1 ≤ m → newMultBound m ≤ |leftmostEulerianRoot (2 * m)|) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ prevMultBound n - univariateRelaxationBound n)
        (fun n : ℕ ↦ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ n) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ prevMultBound n - univariateRelaxationBound n) Filter.atTop (nhds 0) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun m : ℕ ↦ newMultBound m - univariateRelaxationBound (2 * m))
        (fun m : ℕ ↦ (3 / 8 : ℝ) * (9 / 8 : ℝ) ^ m) ∧
      Filter.Tendsto
        (fun m : ℕ ↦ newMultBound m - univariateRelaxationBound (2 * m))
        Filter.atTop Filter.atTop :=
  ⟨fun _ hn ↦ univariateRelaxationBound_le_abs_leftmostEulerianRoot hn,
   fun _ hn ↦ prevMultBound_le_abs_leftmostEulerianRoot hn,
   fun _ hm ↦ newMultBound_le_abs_leftmostEulerianRoot hm,
   isEquivalent_prevMultBound_sub_univariate,
   tendsto_prevMultBound_sub_univariate_zero,
   isEquivalent_newMultBound_sub_univariate,
   tendsto_newMultBound_sub_univariate_atTop⟩

end Papers.arxiv_2507_18434
