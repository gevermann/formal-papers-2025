module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, "Stack-sorting preimages and
   0-1-trees", arXiv:2505.18295, https://arxiv.org/abs/2505.18295, DOI:
   https://doi.org/10.46298/dmtcs.16393. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18295.Avoid132And312
public import Papers.arxiv_2505_18295.Avoid231And312
public import Papers.arxiv_2505_18295.LayeredPermutations
public import Papers.arxiv_2505_18295.PermutationDecomposition
public import Papers.arxiv_2505_18295.ZeroOneTrees

/-!
# Stack-Sorting Preimages and 0-1 Trees (`arXiv:2505.18295`)

Complete Lean 4 formalization of Miklós Bóna, *Stack-sorting preimages and 0-1 trees*
(`arXiv:2505.18295`, published in *Discrete Mathematics & Theoretical Computer Science*, vol. 28:1,
Permutation Patterns 2025, 2026, `doi:10.46298/dmtcs.16393`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Section 1 & Section 2 (`Papers.arxiv_2505_18295.ZeroOneTrees`)**:
  - `Papers.arxiv_2505_18295.perm3752416` and `Papers.arxiv_2505_18295.perm2413_le_perm3752416`:
    Section 1 pattern-containment witness ($p = 3752416$ contains $q = 2413$).
  - `Papers.arxiv_2505_18295.stackPreimage21` and
    `Papers.arxiv_2505_18295.card_stackPreimage21`:
    classical Catalan enumeration $|s^{-1}(\mathrm{Av}_n(21))| = C_n$.
  - `Papers.arxiv_2505_18295.zeroOneTreeCount`,
    `Papers.arxiv_2505_18295.zeroOneTreeCount_recurrence`,
    `Papers.arxiv_2505_18295.zeroOneTreeCount_three`,
    `Papers.arxiv_2505_18295.zeroOneTreeOGF_functional_eq`, and
    `Papers.arxiv_2505_18295.zeroOneTreeOGF_analytic_closed_form`:
    0-1 tree counts $a_n$, Equation (1), Figure 1 ($a_3 = 6$), and Proposition 2.2.
- **Section 3 (`Papers.arxiv_2505_18295.PermutationDecomposition`,
  `Papers.arxiv_2505_18295.Avoid132And312`)**:
  - `Papers.arxiv_2505_18295.mem_avoids132And312_iff_lrMax_or_lrMin` and
    `Papers.arxiv_2505_18295.card_avoids132And312`: left-to-right maxima/minima characterization
    and $|\mathrm{Av}_n(132, 312)| = 2^{n-1}$ (Figure 2).
  - `Papers.arxiv_2505_18295.bSeq_recurrence` and
    `Papers.arxiv_2505_18295.bSeq_eq_booleanCatalan`: Theorem 3.1 ($b_n = a_n$).
  - `Papers.arxiv_2505_18295.example32PermMin` and
    `Papers.arxiv_2505_18295.example32PermMax`: Example 3.2 and Figure 3.
- **Section 4 (`Papers.arxiv_2505_18295.LayeredPermutations`,
  `Papers.arxiv_2505_18295.Avoid231And312`)**:
  - `Papers.arxiv_2505_18295.mem_avoids231And312_iff_isLayered` and
    `Papers.arxiv_2505_18295.card_avoids231And312`: layered permutation characterization and
    $|\mathrm{Av}_n(231, 312)| = 2^{n-1}$ (Figure 4).
  - `Papers.arxiv_2505_18295.fSeq_recurrence` and
    `Papers.arxiv_2505_18295.fSeq_eq_booleanCatalan`: Theorem 4.1 ($f_n = a_n$).
  - `Papers.arxiv_2505_18295.example42_perm1`, `Papers.arxiv_2505_18295.example42_perm2`, and
    `Papers.arxiv_2505_18295.example42_witnesses`: Example 4.2 and Figure 5.
- **Combined equivalence and generating functions (`Papers.arxiv_2505_18295`)**:
  - `Papers.arxiv_2505_18295.bSeq_eq_fSeq_eq_zeroOneTreeCount`: equality
    $|s^{-1}(\mathrm{Av}_n(132, 312))| = |s^{-1}(\mathrm{Av}_n(231, 312))| = a_n$ for all $n \ge 0$.
  - `Papers.arxiv_2505_18295.bSeqOGF_analytic_closed_form` and
    `Papers.arxiv_2505_18295.fSeqOGF_analytic_closed_form`: the Section 1 generating function
    chain $\sum_{n \ge 1} |s^{-1}(\mathrm{Av}_n(132, 312))| z^n =
    \sum_{n \ge 1} |s^{-1}(\mathrm{Av}_n(231, 312))| z^n =
    (1 - 2 z - \sqrt{1 - 4 z - 4 z^2}) / (4 z)$.

## Source correspondence

- `0-1-trees_final.tex`:
  - Section 1 (`\section{Introduction}`): `ZeroOneTrees.lean` and
    `bSeqOGF_analytic_closed_form` / `fSeqOGF_analytic_closed_form`.
  - Section 2 (`\section{0-1-Trees}`, Definition 2.1, Figure 1, Equation (1), Proposition 2.2):
    `ZeroOneTrees.lean`.
  - Section 3 (`\section{Determining $|s^{-1}(\av_n(132,312))|$.}`, Figure 2, Theorem 3.1,
    Example 3.2, Figure 3): `PermutationDecomposition.lean`, `Avoid132And312.lean`.
  - Section 4 (`\section{Determining $|s^{-1}(\av_n(231,312))|$.}`, Figure 4, Theorem 4.1,
    Example 4.2, Figure 5): `LayeredPermutations.lean`, `Avoid231And312.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_18295

/-- For every $n \ge 0$, the stack-sorting preimage counts $b_n$ and $f_n$ both coincide with the
0-1 tree count $a_n$ (and hence with the Boolean-Catalan number `Nat.booleanCatalan n`). -/
theorem bSeq_eq_fSeq_eq_zeroOneTreeCount (n : ℕ) :
    bSeq n = fSeq n ∧ fSeq n = zeroOneTreeCount n := by
  rw [bSeq_eq_booleanCatalan, fSeq_eq_booleanCatalan, zeroOneTreeCount_eq_booleanCatalan]
  exact ⟨rfl, rfl⟩

/-- Closed-form analytic generating function for $b_n = |s^{-1}(\mathrm{Av}_n(132, 312))|$ on
$0 < |z| < (\sqrt{2} - 1) / 2$ (Section 1). -/
theorem bSeqOGF_analytic_closed_form {z : ℝ} (hz0 : z ≠ 0)
    (hz : |z| < (Real.sqrt 2 - 1) / 2) :
    ∑' n, (bSeq (n + 1) : ℝ) * z ^ (n + 1) =
      (1 - 2 * z - Real.sqrt (1 - 4 * z - 4 * z ^ 2)) / (4 * z) := by
  have hsum : Summable fun n ↦ (zeroOneTreeCount n : ℝ) * z ^ n :=
    summable_zeroOneTreeCount_real hz
  have hsplit : ∑' n, (zeroOneTreeCount n : ℝ) * z ^ n =
      (zeroOneTreeCount 0 : ℝ) * z ^ 0 + ∑' n, (zeroOneTreeCount (n + 1) : ℝ) * z ^ (n + 1) :=
    hsum.tsum_eq_zero_add
  have h0 : (zeroOneTreeCount 0 : ℝ) * z ^ 0 = 0 := by simp
  have hcongr : (∑' n, (bSeq (n + 1) : ℝ) * z ^ (n + 1)) =
      ∑' n, (zeroOneTreeCount (n + 1) : ℝ) * z ^ (n + 1) := by
    refine tsum_congr fun n ↦ ?_
    rw [(bSeq_eq_fSeq_eq_zeroOneTreeCount (n + 1)).1, (bSeq_eq_fSeq_eq_zeroOneTreeCount (n + 1)).2]
  rw [hcongr, ← zero_add (∑' n, (zeroOneTreeCount (n + 1) : ℝ) * z ^ (n + 1)), ← h0, ← hsplit]
  exact zeroOneTreeOGF_analytic_closed_form hz0 hz

/-- Closed-form analytic generating function for $f_n = |s^{-1}(\mathrm{Av}_n(231, 312))|$ on
$0 < |z| < (\sqrt{2} - 1) / 2$ (Section 1). -/
theorem fSeqOGF_analytic_closed_form {z : ℝ} (hz0 : z ≠ 0)
    (hz : |z| < (Real.sqrt 2 - 1) / 2) :
    ∑' n, (fSeq (n + 1) : ℝ) * z ^ (n + 1) =
      (1 - 2 * z - Real.sqrt (1 - 4 * z - 4 * z ^ 2)) / (4 * z) := by
  have hcongr : (∑' n, (fSeq (n + 1) : ℝ) * z ^ (n + 1)) =
      ∑' n, (bSeq (n + 1) : ℝ) * z ^ (n + 1) := by
    refine tsum_congr fun n ↦ ?_
    rw [(bSeq_eq_fSeq_eq_zeroOneTreeCount (n + 1)).1]
  rw [hcongr]
  exact bSeqOGF_analytic_closed_form hz0 hz

end Papers.arxiv_2505_18295
