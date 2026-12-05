module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Javier Martín Goñi,
   Joscha Prochno, "Limit theorems for the distance between two random points in $l_p^n$-balls",
   arXiv:2512.24367 (v2), https://arxiv.org/abs/2512.24367v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.Basic
public import Papers.arxiv_2512_24367.Defs
public import Papers.arxiv_2512_24367.GeneralizedGaussian
public import Papers.arxiv_2512_24367.Preliminaries
public import Papers.arxiv_2512_24367.SchechtmanZinn
public import Papers.arxiv_2512_24367.CubeCLT
public import Papers.arxiv_2512_24367.CubeLDP
public import Papers.arxiv_2512_24367.LpBallLDP
public import Papers.arxiv_2512_24367.LpLessTwoLDP

/-!
# Standing-Hypothesis Non-Vacuity Witnesses

Simultaneous non-degenerate non-vacuity witnesses for all standing hypotheses of
`20261026_distance.tex` (`arXiv:2512.24367v2`) across all three
regimes ($2 \le p < \infty$, $1 \le p < 2$, and $p = \infty$).

## Main declarations

- `Papers.arxiv_2512_24367.standing_hypotheses_nonvacuous_lp`: witness for $p = 3 \ge 2$, $n = 2$.
- `Papers.arxiv_2512_24367.standing_hypotheses_nonvacuous_lp_less_two`: witness for
  $p = 3/2 \in [1, 2)$, $n = 2$.
- `Papers.arxiv_2512_24367.standing_hypotheses_nonvacuous_cube`: witness for
  $p = \infty$, $n = 2$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2512_24367

/-- Simultaneous non-vacuity witness for all standing hypotheses of `arXiv:2512.24367v2` in the
$l_p^n$ regime with $p \ge 2$ ($p = 3$, dimension $n = 2$). -/
theorem standing_hypotheses_nonvacuous_lp :
    ∃ p : ℝ, ∃ n : ℕ, 1 ≤ p ∧ 2 ≤ p ∧ 1 ≤ n ∧
      IsProbabilityMeasure (coneMeasure p n) ∧
      IsProbabilityMeasure (lpBallUniformMeasure p n) ∧
      IsProbabilityMeasure (genGaussianV2Measure p) ∧
      IsGoodRateFunction (lpBoundaryRate5 p) ∧
      IsGoodRateFunction (lpBallRate5 p) ∧
      0 < cltVariance p :=
  ⟨3, 2, by norm_num, by norm_num, by norm_num,
    isProbabilityMeasure_coneMeasure (by norm_num) (by norm_num),
    isProbabilityMeasure_lpBallUniformMeasure (by norm_num) (by norm_num),
    isProbabilityMeasure_genGaussianV2Measure (by norm_num),
    isGoodRateFunction_lpBoundaryRate5 (by norm_num),
    isGoodRateFunction_lpBallRate5 (by norm_num),
    cltVariance_pos (by norm_num)⟩

/-- Simultaneous non-vacuity witness for all standing hypotheses of `arXiv:2512.24367v2` in the
$l_p^n$ regime with $1 \le p < 2$ ($p = 3/2$, dimension $n = 2$). -/
theorem standing_hypotheses_nonvacuous_lp_less_two :
    ∃ p : ℝ, ∃ n : ℕ, 1 ≤ p ∧ p < 2 ∧ 1 ≤ n ∧
      IsProbabilityMeasure (coneMeasure p n) ∧
      IsProbabilityMeasure (lpBallUniformMeasure p n) ∧
      IsProbabilityMeasure (genGaussianV2Measure p) ∧
      IsGoodRateFunction (lpLessTwoRate p) ∧
      0 < cltVariance p :=
  ⟨3 / 2, 2, by norm_num, by norm_num, by norm_num,
    isProbabilityMeasure_coneMeasure (by norm_num) (by norm_num),
    isProbabilityMeasure_lpBallUniformMeasure (by norm_num) (by norm_num),
    isProbabilityMeasure_genGaussianV2Measure (by norm_num),
    isGoodRateFunction_lpLessTwoRate (by norm_num) (by norm_num),
    cltVariance_pos (by norm_num)⟩

/-- Simultaneous non-vacuity witness for all standing hypotheses of `arXiv:2512.24367v2` in the
$l_\infty^n$ cube regime (dimension $n = 2$). -/
theorem standing_hypotheses_nonvacuous_cube :
    ∃ n : ℕ, 1 ≤ n ∧
      IsProbabilityMeasure (linfBallUniformMeasure n) ∧
      IsProbabilityMeasure (linfSphereUniformMeasure n) ∧
      IsGoodRateFunction cubeRate :=
  ⟨2, by norm_num,
    isProbabilityMeasure_linfBallUniformMeasure 2,
    isProbabilityMeasure_linfSphereUniformMeasure 1,
    isGoodRateFunction_cubeRate⟩

end Papers.arxiv_2512_24367
