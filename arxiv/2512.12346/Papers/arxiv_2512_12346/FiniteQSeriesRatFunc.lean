module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Aritram Dhar, "On
   Glaisher's Partition Theorem", arXiv:2512.12346, https://arxiv.org/abs/2512.12346. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

import Papers.arxiv_2512_12346.FiniteQSeries

/-!
# Rational Function Identity for Finite Glaisher q-Series

This module isolates the universal rational-function specialization
`one_add_sum_glaisherMod_ratFunc` in `RatFunc K` of Theorem 1.8
from George E. Andrews and Aritram Dhar, *On Glaisher's Partition Theorem* (`arXiv:2512.12346v3`).

## Main declarations

* `one_add_sum_glaisherMod_ratFunc`: universal identity in `RatFunc K` over any field `K`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_12346

/-- Universal rational-function identity in `RatFunc K` over any field `K`: for integers
$m \ge 2$ and $N \ge 1$, the finite Glaisher $q$-series in the indeterminate
$X = \mathrm{RatFunc.X}$ equals $(X^m; X^m)_N / (X; X)_{m N}$. -/
theorem one_add_sum_glaisherMod_ratFunc (K : Type*) [Field K] {m N : ℕ}
    (hm : 2 ≤ m) (hN : 1 ≤ N) :
    1 + ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (m - 1),
        (RatFunc.X : RatFunc K) ^ (m * n - j) /
          ((∏ r ∈ Finset.Icc 1 (m - j),
              TauCeti.qPochhammer ((RatFunc.X : RatFunc K) ^ r) (RatFunc.X ^ m) n) *
            (∏ r ∈ Finset.Icc (m - j + 1) (m - 1),
              TauCeti.qPochhammer ((RatFunc.X : RatFunc K) ^ r) (RatFunc.X ^ m) (n - 1))) =
      TauCeti.qPochhammer ((RatFunc.X : RatFunc K) ^ m) (RatFunc.X ^ m) N /
        TauCeti.qPochhammer (RatFunc.X : RatFunc K) RatFunc.X (m * N) := by
  refine one_add_sum_glaisherMod_eq_div_field hm hN ?_
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ hk
  have hp : (Polynomial.X : Polynomial K) * Polynomial.X ^ k = 1 := by
    apply RatFunc.algebraMap_injective K
    simpa only [map_mul, map_pow, map_one, RatFunc.algebraMap_X] using hk
  have heval := congr_arg (Polynomial.eval 0) hp
  simp at heval

end Papers.arxiv_2512_12346
