module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20398.FourFermiSparseBridge

import Mathlib.Data.Nat.Factorial.Basic

/-!
# Explicit Four-Fermi Transverse Partition Polynomials and Erratum 2

Evaluates the exact finite-`(p, m)` transverse four-fermion partition function `transPartitionFn`
(`Z_⊥(ν^2, N)`) for all cases tabulated in Section 5.4 of Delporte, La Scala, Sasakura, and
Toriumi (`arXiv:2510.20398v1`), namely `(p = 3, N = 4..7)` and `(p = 4, N = 5..7)` at `α = 1`:

* `p = 3`: `m = 1` (`N = 4`), `m = 2` (`N = 5`), `m = 3` (`N = 6`), `m = 4` (`N = 7`);
* `p = 4`: `m = 1` (`N = 5`), `m = 2` (`N = 6`), `m = 3` (`N = 7`), obtained via the copy–flavour
  swap symmetry `transPartitionFn_swap` together with `fast_2_3`, `fast_2_4`, `fast_3_3`, and
  `fast_3_4`;
* **Erratum 2** (`main.tex:994`): for `p = 3, N = 6, α = 1`, the source prints `-6/36 ν^6` in the
  `N = 6` entry of `eq:pf-wick-contractions`, whereas the exact coefficient of `ν^6` is `-5/36`
  (disproved at `ν = 1`, `205 / 1152 ≠ 173 / 1152`, and for every `ν ≠ 0`).

## Main declarations

* `Papers.arxiv_2510_20398.transPartitionFn_three_one`,
  `Papers.arxiv_2510_20398.transPartitionFn_three_two`,
  `Papers.arxiv_2510_20398.transPartitionFn_three_three`,
  `Papers.arxiv_2510_20398.transPartitionFn_three_four`.
* `Papers.arxiv_2510_20398.transPartitionFn_four_one`,
  `Papers.arxiv_2510_20398.transPartitionFn_four_two`,
  `Papers.arxiv_2510_20398.transPartitionFn_four_three`.
* `Papers.arxiv_2510_20398.transPartitionFn_p3_N4`,
  `Papers.arxiv_2510_20398.transPartitionFn_p3_N5`,
  `Papers.arxiv_2510_20398.transPartitionFn_p3_N6`,
  `Papers.arxiv_2510_20398.transPartitionFn_p3_N7`,
  `Papers.arxiv_2510_20398.transPartitionFn_p4_N5`,
  `Papers.arxiv_2510_20398.transPartitionFn_p4_N6`,
  `Papers.arxiv_2510_20398.transPartitionFn_p4_N7`.
* `Papers.arxiv_2510_20398.erratum2_p3_N6_polynomial_counterexample`,
  `Papers.arxiv_2510_20398.erratum2_p3_N6_ne_printed`.

## Source correspondence & errata

* `arXiv:2510.20398v1`, Section 5.4 (`main.tex:988-1006`).
* **Erratum 2** (`main.tex:994`): printed `-(6/36) ν^6` at `(p = 3, N = 6, α = 1)` should be
  `-(5/36) ν^6`.
-/

public section

namespace Papers.arxiv_2510_20398

section ExplicitPolynomials

/-- Explicit polynomial `transPartitionFn 3 1 c = 1` (`p = 3, N = 4`). -/
theorem transPartitionFn_three_one (c : ℝ) : transPartitionFn 3 1 c = 1 :=
  transPartitionFn_one_right 3 c

/-- Explicit polynomial `transPartitionFn 3 2 c = 1 - 12 c + 60 c^2` (`p = 3, N = 5`). -/
theorem transPartitionFn_three_two (c : ℝ) :
    transPartitionFn 3 2 c = 1 - 12 * c + 60 * c ^ 2 := by
  rw [transPartitionFn_swap 3 2 c, transPartitionFn_eq_evalZPolyFast 2 3 c, fast_2_3]
  simp only [evalIntPoly_cons, evalIntPoly_nil]
  push_cast
  ring

/-- Explicit polynomial `transPartitionFn 3 3 c` (`p = 3, N = 6`). -/
theorem transPartitionFn_three_three (c : ℝ) :
    transPartitionFn 3 3 c =
      1 - 36 * c + 468 * c ^ 2 - 1920 * c ^ 3 + 1440 * c ^ 4 := by
  rw [transPartitionFn_eq_evalZPolyFast 3 3 c, fast_3_3]
  simp only [evalIntPoly_cons, evalIntPoly_nil]
  push_cast
  ring

/-- Explicit polynomial `transPartitionFn 3 4 c` (`p = 3, N = 7`). -/
theorem transPartitionFn_three_four (c : ℝ) :
    transPartitionFn 3 4 c =
      1 - 72 * c + 1944 * c ^ 2 - 22752 * c ^ 3 + 110160 * c ^ 4 -
        172800 * c ^ 5 + 69120 * c ^ 6 := by
  rw [transPartitionFn_eq_evalZPolyFast 3 4 c, fast_3_4]
  simp only [evalIntPoly_cons, evalIntPoly_nil]
  push_cast
  ring

/-- Explicit polynomial `transPartitionFn 4 1 c = 1` (`p = 4, N = 5`). -/
theorem transPartitionFn_four_one (c : ℝ) : transPartitionFn 4 1 c = 1 :=
  transPartitionFn_one_right 4 c

/-- Explicit polynomial `transPartitionFn 4 2 c` (`p = 4, N = 6`). -/
theorem transPartitionFn_four_two (c : ℝ) :
    transPartitionFn 4 2 c = 1 - 24 * c + 216 * c ^ 2 - 480 * c ^ 3 + 720 * c ^ 4 := by
  rw [transPartitionFn_swap 4 2 c, transPartitionFn_eq_evalZPolyFast 2 4 c, fast_2_4]
  simp only [evalIntPoly_cons, evalIntPoly_nil]
  push_cast
  ring

/-- Explicit polynomial `transPartitionFn 4 3 c` (`p = 4, N = 7`), matching
`transPartitionFn 3 4 c` by copy–flavour swap duality `transPartitionFn_swap`. -/
theorem transPartitionFn_four_three (c : ℝ) :
    transPartitionFn 4 3 c =
      1 - 72 * c + 1944 * c ^ 2 - 22752 * c ^ 3 + 110160 * c ^ 4 -
        172800 * c ^ 5 + 69120 * c ^ 6 := by
  rw [transPartitionFn_swap 4 3 c, transPartitionFn_three_four]

/-- `Z_⊥(ν^2, 4) = 1` for `p = 3, N = 4, α = 1` (`main.tex:992`). -/
theorem transPartitionFn_p3_N4 (ν : ℝ) :
    transPartitionFn 3 (4 - 3) (ν ^ (2 * (3 - 2)) / (4 * 1 * (Nat.factorial 3 : ℝ))) = 1 :=
  transPartitionFn_three_one _

/-- `Z_⊥(ν^2, 5) = 1 - (1 / 2) ν^2 + (5 / 48) ν^4` for `p = 3, N = 5, α = 1`
(`main.tex:993`). -/
theorem transPartitionFn_p3_N5 (ν : ℝ) :
    transPartitionFn 3 (5 - 3) (ν ^ (2 * (3 - 2)) / (4 * 1 * (Nat.factorial 3 : ℝ))) =
      1 - (1 / 2) * ν ^ 2 + (5 / 48) * ν ^ 4 := by
  rw [show 5 - 3 = 2 by rfl, transPartitionFn_three_two]
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial_succ]
  rw [hfac, show 2 * (3 - 2) = 2 by rfl]
  ring

/-- Exact (Erratum 2 repaired) `Z_⊥(ν^2, 6)` for `p = 3, N = 6, α = 1`:
`1 - (3 / 2) ν^2 + (13 / 16) ν^4 - (5 / 36) ν^6 + (5 / 1152) ν^8`
(correcting `-6/36 ν^6` in `main.tex:994`). -/
theorem transPartitionFn_p3_N6 (ν : ℝ) :
    transPartitionFn 3 (6 - 3) (ν ^ (2 * (3 - 2)) / (4 * 1 * (Nat.factorial 3 : ℝ))) =
      1 - (3 / 2) * ν ^ 2 + (13 / 16) * ν ^ 4 - (5 / 36) * ν ^ 6 + (5 / 1152) * ν ^ 8 := by
  rw [show 6 - 3 = 3 by rfl, transPartitionFn_three_three]
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial_succ]
  rw [hfac, show 2 * (3 - 2) = 2 by rfl]
  ring

/-- `Z_⊥(ν^2, 7)` for `p = 3, N = 7, α = 1` (`main.tex:995`). -/
theorem transPartitionFn_p3_N7 (ν : ℝ) :
    transPartitionFn 3 (7 - 3) (ν ^ (2 * (3 - 2)) / (4 * 1 * (Nat.factorial 3 : ℝ))) =
      1 - 3 * ν ^ 2 + (27 / 8) * ν ^ 4 - (79 / 48) * ν ^ 6 + (85 / 256) * ν ^ 8 -
        (25 / 1152) * ν ^ 10 + (5 / 13824) * ν ^ 12 := by
  rw [show 7 - 3 = 4 by rfl, transPartitionFn_three_four]
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial_succ]
  rw [hfac, show 2 * (3 - 2) = 2 by rfl]
  ring

/-- `Z_⊥(ν^2, 5) = 1` for `p = 4, N = 5, α = 1` (`main.tex:1002`). -/
theorem transPartitionFn_p4_N5 (ν : ℝ) :
    transPartitionFn 4 (5 - 4) (ν ^ (2 * (4 - 2)) / (4 * 1 * (Nat.factorial 4 : ℝ))) = 1 :=
  transPartitionFn_four_one _

/-- `Z_⊥(ν^2, 6)` for `p = 4, N = 6, α = 1` (`main.tex:1003`). -/
theorem transPartitionFn_p4_N6 (ν : ℝ) :
    transPartitionFn 4 (6 - 4) (ν ^ (2 * (4 - 2)) / (4 * 1 * (Nat.factorial 4 : ℝ))) =
      1 - (1 / 4) * ν ^ 4 + (3 / 128) * ν ^ 8 - (5 / 9216) * ν ^ 12 +
        (5 / 589824) * ν ^ 16 := by
  rw [show 6 - 4 = 2 by rfl, transPartitionFn_four_two]
  have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial_succ]
  rw [hfac, show 2 * (4 - 2) = 4 by rfl]
  ring

/-- `Z_⊥(ν^2, 7)` for `p = 4, N = 7, α = 1` (`main.tex:1004`). -/
theorem transPartitionFn_p4_N7 (ν : ℝ) :
    transPartitionFn 4 (7 - 4) (ν ^ (2 * (4 - 2)) / (4 * 1 * (Nat.factorial 4 : ℝ))) =
      1 - (3 / 4) * ν ^ 4 + (27 / 128) * ν ^ 8 - (79 / 3072) * ν ^ 12 +
        (85 / 65536) * ν ^ 16 - (25 / 1179648) * ν ^ 20 + (5 / 56623104) * ν ^ 24 := by
  rw [show 7 - 4 = 3 by rfl, transPartitionFn_four_three]
  have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial_succ]
  rw [hfac, show 2 * (4 - 2) = 4 by rfl]
  ring

/-- **Erratum 2 (`arXiv:2510.20398v1`, `main.tex:994`)**: for `p = 3, N = 6, α = 1`, the source
prints `-(6 / 36) ν^6` in the `N = 6` polynomial whereas the exact coefficient of `ν^6` is
`-(5 / 36)`. At `ν = 1`, the true partition value is `205 / 1152`, whereas the printed formula
evaluates to `173 / 1152`. -/
theorem erratum2_p3_N6_polynomial_counterexample :
    let ν : ℝ := 1
    transPartitionFn 3 (6 - 3) (ν ^ (2 * (3 - 2)) / (4 * 1 * (Nat.factorial 3 : ℝ))) =
        205 / 1152 ∧
      transPartitionFn 3 (6 - 3) (ν ^ (2 * (3 - 2)) / (4 * 1 * (Nat.factorial 3 : ℝ))) ≠
        1 - (3 / 2 : ℝ) * ν ^ 2 + (13 / 16) * ν ^ 4 - (6 / 36) * ν ^ 6 +
          (5 / 1152) * ν ^ 8 := by
  intro ν
  rw [transPartitionFn_p3_N6]
  norm_num [ν]

/-- General nonzero-`ν` disproof of the printed `(p = 3, N = 6, α = 1)` polynomial at
`main.tex:994`: the discrepancy equals `ν^6 / 36 ≠ 0`. -/
theorem erratum2_p3_N6_ne_printed {ν : ℝ} (hν : ν ≠ 0) :
    transPartitionFn 3 (6 - 3) (ν ^ (2 * (3 - 2)) / (4 * 1 * (Nat.factorial 3 : ℝ))) ≠
      1 - (3 / 2 : ℝ) * ν ^ 2 + (13 / 16) * ν ^ 4 - (6 / 36) * ν ^ 6 +
        (5 / 1152) * ν ^ 8 := by
  rw [transPartitionFn_p3_N6]
  intro h
  exact pow_ne_zero 6 hν (by linarith)

end ExplicitPolynomials

end Papers.arxiv_2510_20398
