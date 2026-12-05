module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxi Nie, Yibo Ren, Hehui Wu,
   "Decomposition of Cliques into $k$-Star-Forests", arXiv:2509.18567,
   https://arxiv.org/abs/2509.18567. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18567.Case16
public import Papers.arxiv_2509_18567.Case12mAdd4
public import Papers.arxiv_2509_18567.Case27AndBlowup

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Headline Theorems and Disproof of the Pach–Saghafian–Schnider Conjecture

This module formalizes (under standard Lean axioms) the $k \ge 4$ headline theorem
`thm:4-star` of `main.tex` (`arXiv:2509.18567`, submitted
2025-09-23), the exact value $F_4(16) = 10$ and concrete non-vacuity witness $F_4(28) = 16$, and
the explicit counterexample families disproving the Pach–Saghafian–Schnider conjecture
(`conj:star`) for $k = 3$ (all positive multiples of $27$) and for every $k \ge 4$ (all
$n = 12m + 4$ with $k \le 3m$).

## Main declarations

- `Papers.arxiv_2509_18567.completeKStarForestNumber_four_16_eq`: exact value `F_4(16) = 10`.
- `Papers.arxiv_2509_18567.thm_4_star`: for `4 ≤ k`, `2 * k < n`, and `n % 12 = 4`,
  `F_k(n) = n / 2 + 2`.
- `Papers.arxiv_2509_18567.completeKStarForestNumber_four_28_eq`: concrete witness `F_4(28) = 16`
  for `thm_4_star` (with `k = 4`, `n = 28`).
- `Papers.arxiv_2509_18567.completeKStarForestNumber_three_27_lt_pss` and
  `Papers.arxiv_2509_18567.thm_3_star_lt_pss_of_dvd`: counterexamples
  `F_3(27 * t) < ⌈2 * (27 * t) / 3⌉` for all `t ≥ 1`.
- `Papers.arxiv_2509_18567.thm_4_star_lt_pss`: counterexamples
  `F_k(12 * m + 4) < ⌈(k + 1) * (12 * m + 4) / (2 * k)⌉` for all `k ≥ 4` and `k ≤ 3 * m`.
- `Papers.arxiv_2509_18567.not_pachSaghafianSchniderConjecture`: formal refutation
  `¬ SimpleGraph.PachSaghafianSchniderConjecture`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`\label{conj:star}`, lines 80–84): `completeKStarForestNumber_three_27_lt_pss`,
  `thm_3_star_lt_pss_of_dvd`, `thm_4_star_lt_pss`, `not_pachSaghafianSchniderConjecture`.
- Section 1 (`\label{thm:4-star}`, lines 90–94) and Section 3 (`\label{sec:4-star}`, line 429):
  `completeKStarForestNumber_four_16_eq`, `thm_4_star`, `completeKStarForestNumber_four_28_eq`.

## Formalization Notes

None in the statements of `thm:3-star`, `thm:4-star`, or the refutation of `conj:star`; see
`README.md#formalization-notes` for compiled-source discrepancies in `thm:2-forest`,
`thm:broken double star`, and the literal Section 3 long-distance
formulas/diagrams.
-/

public section

namespace Papers.arxiv_2509_18567

/-- Exact `4`-star-forest number of `K_{16}`: `F_4(16) = 10`. -/
theorem completeKStarForestNumber_four_16_eq :
    SimpleGraph.completeKStarForestNumber 4 16 = 10 := by
  have hge := completeKStarForestNumber_ge_half_add_two (k := 4) (n := 16)
    (by decide) ⟨8, by decide⟩ (by decide)
  have hle := completeKStarForestNumber_four_16_le
  omega

/-- **Exact $k$-star-forest number for $k \ge 4$ and $n \equiv 4 \pmod{12}$ (`thm:4-star`)**:
for all `k ≥ 4`, `2 * k < n`, and `n % 12 = 4`, `F_k(n) = n / 2 + 2`. -/
theorem thm_4_star {k n : ℕ} (hk : 4 ≤ k) (hkn : 2 * k < n) (hmod : n % 12 = 4) :
    SimpleGraph.completeKStarForestNumber k n = n / 2 + 2 := by
  let m : ℕ := n / 12
  have hn_eq : n = 12 * m + 4 := by omega
  have hm : 1 ≤ m := by omega
  have heven : 2 ∣ n := ⟨6 * m + 2, by omega⟩
  have hge : n / 2 + 2 ≤ SimpleGraph.completeKStarForestNumber k n :=
    completeKStarForestNumber_ge_half_add_two (by omega) heven hkn
  have hanti : SimpleGraph.completeKStarForestNumber k n ≤
      SimpleGraph.completeKStarForestNumber 4 n :=
    SimpleGraph.completeKStarForestNumber_anti_k (by decide) hk n
  have hle4 : SimpleGraph.completeKStarForestNumber 4 n ≤ 6 * m + 4 := by
    rw [hn_eq]
    exact completeKStarForestNumber_four_12m_add_4_le m hm
  omega

/-- Concrete non-vacuity witness for `thm_4_star` at `k = 4`, `n = 28`: `F_4(28) = 16`. -/
theorem completeKStarForestNumber_four_28_eq :
    SimpleGraph.completeKStarForestNumber 4 28 = 16 :=
  thm_4_star (by decide) (by decide) (by decide)

/-- Counterexample at `k = 3`, `n = 27`: `F_3(27) = 15 < 18 = ⌈4 * 27 / 6⌉`. -/
theorem completeKStarForestNumber_three_27_lt_pss :
    SimpleGraph.completeKStarForestNumber 3 27 <
      Nat.ceil ((((3 + 1 : ℕ) : ℝ) * ((27 : ℕ) : ℝ)) / (2 * ((3 : ℕ) : ℝ))) := by
  rw [completeKStarForestNumber_three_27_eq, Nat.lt_ceil, lt_div_iff₀ (by positivity)]
  norm_num

/-- Infinite `3`-star-forest counterexample family (`n = 27 * t`, `t ≥ 1`) to the
Pach–Saghafian–Schnider bound: `F_3(27 * t) = 15 * t < 18 * t = ⌈4 * (27 * t) / 6⌉`. -/
theorem thm_3_star_lt_pss_of_dvd {t : ℕ} (ht : 1 ≤ t) :
    SimpleGraph.completeKStarForestNumber 3 (27 * t) <
      Nat.ceil ((((3 + 1 : ℕ) : ℝ) * ((27 * t : ℕ) : ℝ)) / (2 * (3 : ℝ))) := by
  have h3 := thm_3_star (n := 27 * t) (by omega) ⟨t, rfl⟩
  have heq : 5 * (27 * t) / 9 = 15 * t := by omega
  rw [h3, heq, Nat.lt_ceil, lt_div_iff₀ (by positivity)]
  push_cast
  have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  linarith

/-- Infinite `k`-star-forest counterexample family (`k ≥ 4`, `k ≤ 3 * m`, `n = 12 * m + 4`) to
the Pach–Saghafian–Schnider bound:
`F_k(12 * m + 4) = 6 * m + 4 < ⌈(k + 1) * (12 * m + 4) / (2 * k)⌉`. -/
theorem thm_4_star_lt_pss {k m : ℕ} (hk : 4 ≤ k) (hkm : k ≤ 3 * m) :
    SimpleGraph.completeKStarForestNumber k (12 * m + 4) <
      Nat.ceil ((((k + 1 : ℕ) : ℝ) * ((12 * m + 4 : ℕ) : ℝ)) / (2 * (k : ℝ))) := by
  have hm : 1 ≤ m := by omega
  have hkn : 2 * k < 12 * m + 4 := by omega
  have hmod : (12 * m + 4) % 12 = 4 := by omega
  have h4 := thm_4_star hk hkn hmod
  have hdiv : (12 * m + 4) / 2 + 2 = 6 * m + 4 := by omega
  rw [h4, hdiv, Nat.lt_ceil, lt_div_iff₀ (by positivity)]
  have hnat : (6 * m + 4) * (2 * k) < (k + 1) * (12 * m + 4) := by
    have hmul : 4 * k < 12 * m + 4 := by omega
    calc
      (6 * m + 4) * (2 * k) = 12 * m * k + 8 * k := by ring
      _ < 12 * m * k + 4 * k + (12 * m + 4) := by omega
      _ = (k + 1) * (12 * m + 4) := by ring
  exact_mod_cast hnat

/-- Refutation of the Pach–Saghafian–Schnider conjecture (`conj:star`). -/
theorem not_pachSaghafianSchniderConjecture :
    ¬ SimpleGraph.PachSaghafianSchniderConjecture := by
  intro hPSS
  rw [SimpleGraph.pachSaghafianSchniderConjecture_def] at hPSS
  have hle := hPSS 3 27 (by decide) (by decide)
  have hlt := completeKStarForestNumber_three_27_lt_pss
  omega

end Papers.arxiv_2509_18567
