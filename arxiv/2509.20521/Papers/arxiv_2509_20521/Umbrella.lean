module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Augustine Munagi, "Scaled
   Arndt Compositions", arXiv:2509.20521 (v1, 2025-09-24), https://arxiv.org/abs/2509.20521v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20521.Bijection
public import Papers.arxiv_2509_20521.RestrictedGenerating
public import Papers.arxiv_2509_20521.Recurrence

/-!
# Scaled Arndt Compositions (`arXiv:2509.20521v1`)

Lean 4 formalization of Brian Hopkins and Augustine Munagi, *Scaled Arndt Compositions*
(`arXiv:2509.20521v1`, `HMx.tex`, Sections 1--3), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical scope and module layout

All paper-specific definitions, lemmas, and theorems are organized inside
`namespace Papers.arxiv_2509_20521` over Mathlib's canonical `Composition n`, `PowerSeries R`,
and `Nat.fib` carriers:

- **`Papers.arxiv_2509_20521.Bijection`** (Sections 1--3, Theorem 1 `\label{big}`, Table 1
  `\label{big23}`): defines scaled Arndt compositions (`IsScaledArndt`, `scaledArndtCompositions`,
  `scaledArndtCount`), proves scaling invariance and greatest-common-divisor reduction
  (`scaledArndtCompositions_mul_left`, `scaledArndtCount_div_gcd`) together with the bounds
  $1 \le a_{s,t}(n) \le 2^{n-1}$ (`scaledArndtCount_bounds`), defines the congruence-class
  representatives $m_r = r + \lceil (r t + 1) / s \rceil$ (`residueTerm`) and allowed residue-part
  compositions (`IsAllowedResiduePart`, `IsCongruenceRestricted`, `congruenceCompositions`,
  `congruenceCompositionCount`), constructs the explicit pair-and-singleton bijection
  `scaledArndtEquivCongruence` and proves Theorem 1
  (`scaledArndtCount_eq_congruenceCompositionCount`) for all positive integers $s$ and $t$,
  verifies the separating examples and all seven pairings of Table 1
  (`image_blocks_scaledArndtCompositions_2_3_6`, `table1_bijection_images`), and formalizes
  Section 3's affine scaled Arndt compositions $s c_{2i-1} > t c_{2i} + k$ (`IsAffineScaledArndt`,
  `affineScaledArndtCount_anti_shift`, `affineScaledArndtCount_two_three_strict_lt`).
- **`Papers.arxiv_2509_20521.RestrictedGenerating`** (Proof of Corollary 2 `\label{rec}` and
  modulus-$5$ series): develops compositions with parts restricted to an arbitrary set $S \subseteq
  \mathbb{N}$ (`HasPartsIn`, `restrictedCompositions`, `restrictedCompositionCount`), proves the
  Heubach--Mansour formal power series identity
  $(1 - \sum_{a \in S,\, a \ge 1} X^a) C_S(X) = 1$
  (`one_sub_partIndicatorSeries_mul_restrictedCompositionSeries`,
  `restrictedCompositionSeries_eq_inv`), specializes to periodic congruence-class part sets
  (`periodicPartSet`) to establish the rational generating function
  (`periodic_denom_mul_restrictedCompositionSeries`) and linear and initial-value recurrences
  (`restrictedCompositionCount_periodic_recurrence`, `restrictedCompositionCount_periodic_le`), and
  verifies the four $s + t = 5$ rational generating series (`periodic_mod5_*`).
- **`Papers.arxiv_2509_20521.Recurrence`** (Corollary 2 `\label{rec}`, Arndt's Fibonacci theorem,
  Table 2 `\label{bigex}`, Table 3 `\label{missing}`): connects `scaledArndtCount` and
  `scaledArndtSeries` directly to `Bijection` and `RestrictedGenerating`, proves the rational
  generating function (`scaledArndtSeries_denom_mul`, `scaledArndtSeries_eq_mul_inv`), the repaired
  Corollary 2 linear recurrence (`scaledArndtCount_recurrence`, `scaledArndtCount_recurrence_Ico`,
  `scaledArndtCount_recurrence_ceil`) for $s + t < n$ and initial-value recurrence
  (`scaledArndtCount_le_add`) for $1 \le n \le s + t$, formalizes the discrepancy and boundary
  counterexamples (`scaledArndtCount_gt_unrepaired_rhs`,
  `corollary2_unrepaired_counterexample_2_3_6`, `recurrence_boundary_ne_at_add_2_3_5`),
  derives Arndt's Fibonacci identity $a_{1,1}(n) = F_n$ for $n \ge 1$
  (`scaledArndtCount_one_one`) together with the $(1, t)$ and $(s, 1)$ families
  (`scaledArndtCount_one_left_recurrence`, `scaledArndtCount_one_right_recurrence`), and verifies
  all 19 coprime residue lists in Table 2 (`table2_residues`) and all 7 counting sequences for
  $1 \le n \le 10$ in Table 3 (`table3_counts`).

## Source correspondence

- Section 1 & Section 2 definitions, scaling invariance, and Fibonacci specialization (`HMx.tex`,
  lines 32--44, 110): `IsScaledArndt`, `scaledArndtCompositions_mul_left`,
  `scaledArndtCount_div_gcd`, `scaledArndtCount_bounds`, `scaledArndtCount_one_one`.
- Theorem 1 (`\label{big}`, `HMx.tex`, lines 45--59): `scaledArndtEquivCongruence`,
  `scaledArndtCount_eq_congruenceCompositionCount`.
- Table 1 (`\label{big23}`, `HMx.tex`, lines 65--74): `image_blocks_scaledArndtCompositions_2_3_6`,
  `table1_bijection_images`, `image_blocks_congruenceCompositions_2_3_6`.
- Table 2 (`\label{bigex}`, `HMx.tex`, lines 78--91): `table2_residues`.
- Corollary 2 (`\label{rec}`, `HMx.tex`, lines 95--110):
  `one_sub_partIndicatorSeries_mul_restrictedCompositionSeries`, `scaledArndtSeries_denom_mul`,
  `scaledArndtCount_recurrence`, `scaledArndtCount_recurrence_Ico`,
  `scaledArndtCount_recurrence_ceil`, `scaledArndtCount_le_add`.
- Modulus-$5$ series and OEIS specializations (`HMx.tex`, lines 112--125):
  `scaledArndtSeries_one_four`, `scaledArndtSeries_two_three`, `scaledArndtSeries_three_two`,
  `scaledArndtSeries_four_one`, `scaledArndtCount_one_left_recurrence`,
  `scaledArndtCount_one_right_recurrence`, `scaledArndtCount_three_four_values`.
- Table 3 (`\label{missing}`, `HMx.tex`, lines 127--142): `table3_counts`.
- Section 3 affine scaled Arndt compositions (`HMx.tex`, lines 145--150): `IsAffineScaledArndt`,
  `affineScaledArndtCompositions_zero`, `affineScaledArndtCount_anti_shift`,
  `affineScaledArndtCount_two_three_strict_lt`.

## Formalization Notes

In Corollary 2 (`\label{rec}`, `HMx.tex`, lines 95--98, `arXiv:2509.20521v1`), the displayed
recurrence sums from $r = 1$ to $s - 1$ without a lower bound on $n$, omitting the $r = 0$
($m_0 = 1$) summand $a_{s,t}(n - 1)$ that is present in the proof's rational generating-function
denominator $1 - x^{s+t} - \sum_{r=0}^{s-1} x^{m_r}$ (`HMx.tex`, line 106) and in all worked
examples (`HMx.tex`, lines 113--141), as well as the threshold $n > s + t$ above the numerator
$1 - x^{s+t}$. See `README.md#formalization-notes` for full details and counterexamples.
-/

namespace Papers.arxiv_2509_20521

end Papers.arxiv_2509_20521
