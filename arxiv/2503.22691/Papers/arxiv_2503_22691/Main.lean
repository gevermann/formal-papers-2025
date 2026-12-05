module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "On Erdős problem #648",
   arXiv:2503.22691, https://arxiv.org/abs/2503.22691. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2503_22691.LowerBound
public import Papers.arxiv_2503_22691.UpperBound

import Mathlib.Analysis.Asymptotics.Theta

/-!
# Main Asymptotic Theorem for Erdős Problem #648

This module combines the upper and lower asymptotic bounds for the extremal function $g(n)$ of
Erdős problem #648 from Stijn Cambie, "On Erdős problem #648" (`arXiv:2503.22691`), establishing
that $g(n) = \Theta((n / \log n)^{1/2})$.

## Main declarations

- `erdos648G_isTheta`: $g(n) = \Theta(\sqrt{n / \log n})$ along `Filter.atTop`.
- `erdos648G_isTheta_rpow`: equivalent $\Theta(((n / \log n))^{1/2})$ formulation using real powers.

## Source correspondence

- `main.tex` (`arXiv:2503.22691`), main theorem (`thm`):
  `erdos648G_isTheta` and `erdos648G_isTheta_rpow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_22691

/-- Main theorem of Cambie on Erdős problem #648: the maximum length $g(n)$ of a positive
strictly increasing sequence $0 < a_1 < \dots < a_t \le n$ with strictly decreasing greatest prime
factors $P(a_1) > \dots > P(a_t)$ satisfies $g(n) = \Theta(\sqrt{n / \log n})$ as
$n \to \infty$. -/
theorem erdos648G_isTheta :
    (fun n : ℕ ↦ (erdos648G n : ℝ)) =Θ[Filter.atTop]
      fun n ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) :=
  ⟨erdos648G_isBigO, isBigO_erdos648G⟩

/-- Real-power variant of `erdos648G_isTheta`:
$g(n) = \Theta((n / \log n)^{1/2})$ as $n \to \infty$. -/
theorem erdos648G_isTheta_rpow :
    (fun n : ℕ ↦ (erdos648G n : ℝ)) =Θ[Filter.atTop]
      fun n ↦ ((n : ℝ) / Real.log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
  simpa only [Real.sqrt_eq_rpow] using erdos648G_isTheta

end Papers.arxiv_2503_22691
