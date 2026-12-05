module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philipp Heering,
"On the Erdős-Ko-Rado problem of flags with type {1, n-3} of finite sets",
arXiv:2506.20556 (v1), https://arxiv.org/abs/2506.20556v1.
Original paper copyright (c) 2025 Philipp Heering, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2506_20556.Defs
public import Papers.arxiv_2506_20556.CycleBound
public import Papers.arxiv_2506_20556.Examples
public import Papers.arxiv_2506_20556.Weights
public import Papers.arxiv_2506_20556.Shifting
public import Papers.arxiv_2506_20556.KeyLemma
public import Papers.arxiv_2506_20556.Induction
public import Papers.arxiv_2506_20556.SmallCases
public import Papers.arxiv_2506_20556.Main

/-!
# On the Erdős–Ko–Rado Problem of Flags with Type `{1, n - 3}` of Finite Sets

Lean 4 formalization of Philipp Heering, *"On the Erdős–Ko–Rado problem of flags with type
`{1, n - 3}` of finite sets"*, `arXiv:2506.20556v1` (2025), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Results

- **Main Theorem (`Theorem 1.3`)**: `Papers.arxiv_2506_20556.indepNum_twoFlagGraph_one_sub_three`
  and `Papers.arxiv_2506_20556.indepNum_setFlagGraph_one_sub_three` — for every finite type `V`
  with `9 ≤ Fintype.card V`,
  `α(Γ(V, 1, |V| - 3)) = α(Γ(V, {1, |V| - 3})) = (Fintype.card V).choose 4 + 42`.
- **Metsch's Theorems (`Theorems 1.1 & 1.2`)**:
  `Papers.arxiv_2506_20556.indepNum_setFlagGraph_of_lt_two_mul_of_add_three_mul_le`
  (`α(Γ(V, {a, b})) = (|V| - 1).choose b * b.choose a` for `|V| < 2b`, `a + 3b ≤ 2|V|`) and
  `Papers.arxiv_2506_20556.indepNum_setFlagGraph_one_sub_two`
  (`α(Γ(V, {1, |V| - 2})) = (Fintype.card V).choose 3 + 2` for `5 ≤ Fintype.card V`).
- **Extremal Flag Families (`Section 3`)**: `Papers.arxiv_2506_20556.TwoFlag.metschExample`
  and `Papers.arxiv_2506_20556.exists_two_distinct_max_indepSet_one_sub_three` (explicit
  extremal families `ℱ_{n-9}(n, 1, n - 3)` and `ℱ_{n-10}(n, 1, n - 3)` of size `n.choose 4 + 42`).
- **Small Cases (`Table 2`, `n = 5, ..., 10`)**: exact independence numbers
  `8, 30, 60, 105, 168, 252` for `Γ(n, 1, n - 3)` proved purely mathematically without
  external computer searches.

## Module Structure

- `Papers/arxiv_2506_20556/Defs.lean`: opposite sets, flags of finite sets, opposition graphs
  `setFlagGraph` / `twoFlagGraph`, Kneser graph specialization, standing opposition lemmas, and
  upper/lower candidate weights.
- `Papers/arxiv_2506_20556/CycleBound.lean`: Metsch's cycle-method theorem (`Theorem 1.1`) and
  exact evaluations for `n = 5, 6, 7, 8`.
- `Papers/arxiv_2506_20556/Examples.lean`: Metsch's extremal families `ℱ_i(n, a, b)`, weight
  characterizations, and exact cardinalities (`n.choose 4 + 42` at `i = n - 9, n - 10`).
- `Papers/arxiv_2506_20556/Weights.lean`: maximal independent set weight gaps (`Lemmas 2.3–2.6`)
  and inclusion-exclusion lower-weight bounds (`Lemmas 5.1 & 5.2`).
- `Papers/arxiv_2506_20556/Shifting.lean`: `i, j`-shifting on subsets, flags, and independent
  sets (`Lemmas 2.7–2.9`), plus existence of left-shifted maximum independent sets.
- `Papers/arxiv_2506_20556/KeyLemma.lean`: two-flag structure in `ℱ₂` (`Lemma 5.3`) and the
  Erdős–Ko–Rado bound `#(ℱ₂.image upper) ≤ n - 2`.
- `Papers/arxiv_2506_20556/Induction.lean`: key maximum-weight theorem for `{0}` at `n ≥ 11`
  (`Lemma 5.4`), sharp `#ℱ₂` vs. `#ℱ₁` bounds for `n = 9, 10`, and the inductive step
  (`Corollary 5.5`).
- `Papers/arxiv_2506_20556/SmallCases.lean`: pure proofs of `α(Γ(9, 1, 6)) = 168` (Metsch's
  Problem 2), `α(Γ(10, 1, 7)) = 252`, and the `n < 9` boundary remarks.
- `Papers/arxiv_2506_20556/Main.lean`: main theorems (`Theorem 1.3` and `Theorem 1.2`).
-/

namespace Papers.arxiv_2506_20556

end Papers.arxiv_2506_20556
