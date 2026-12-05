module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishnu Paudel, James A. Sellers, Haiyang
   Wang, "Elementary Proofs of Recent Congruences for Overpartitions Wherein Non-Overlined Parts
   are Not Divisible by 6", arXiv:2508.03927, https://arxiv.org/abs/2508.03927. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2508_03927.Basic
public import Papers.arxiv_2508_03927.FSeriesBase
public import Papers.arxiv_2508_03927.ThreeDissectionsBase
public import Papers.arxiv_2508_03927.CubicNorms
public import Papers.arxiv_2508_03927.ThreeDissections
public import Papers.arxiv_2508_03927.TwoDissections
public import Papers.arxiv_2508_03927.Theorem1Base
public import Papers.arxiv_2508_03927.Theorem1T1
public import Papers.arxiv_2508_03927.Theorem1T2
public import Papers.arxiv_2508_03927.Theorem2

/-!
# Elementary Proofs of Recent Congruences for Overpartitions

Top-level umbrella module re-exporting all definitions, generating function dissections, and
congruence theorems formalized from Bishnu Paudel, James A. Sellers, and Haiyang Wang,
*Elementary Proofs of Recent Congruences for Overpartitions Wherein Non-Overlined Parts are Not
Divisible by 6*, `arXiv:2508.03927` (`Overpartitions6-regular.tex`,
compiled boundary lines 1–528).

## Main declarations

* `Papers.arxiv_2508_03927.overpartitionNonDivCount_six_lIndex_mod_128`:
  Theorem 1.1 (`\ref{conj}`, `\eqref{R6183...128}`), proving
  $\overline{R_6^*}(18 \cdot 3^{2k+1} n + (153 \cdot 3^{2k} - 1)/4) \equiv 0 \pmod{128}$
  for all integers $n \ge 0$ and $k \ge 0$.
* `Papers.arxiv_2508_03927.overpartitionNonDivCount_six_fiftyFour_add_thirtyEight_mod_128`:
  the $k = 0$ specialization $\overline{R_6^*}(54n + 38) \equiv 0 \pmod{128}$.
* `Papers.arxiv_2508_03927.overpartitionNonDivCount_six_congruences_mod_64_and_24`:
  Theorem 1.2 (`\ref{TR36}`, `\eqref{627n1164}` and `\eqref{681n4724}`), proving
  $\overline{R_6^*}(27n + 11) \equiv 0 \pmod{64}$ and
  $\overline{R_6^*}(81n + 47) \equiv 0 \pmod{24}$ for all $n \ge 0$.
* `Papers.arxiv_2508_03927.overpartitionNonDivCount_six_eightyOne_add_seventyFour_mod_24`:
  the closing remark congruence $\overline{R_6^*}(81n + 74) \equiv 0 \pmod{24}$ for all $n \ge 0$.

## Scope & Axioms

All definitions, intermediate 2- and 3-dissections, inductive congruences, and main theorems are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

See `README.md#formalization-notes` for the missing leading factor `4` in the display on
line 484 of `Overpartitions6-regular.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2508_03927

/-- **Main Theorem 1** (Theorem 1.1 / `\ref{conj}`, `\eqref{R6183...128}`): for all integers
$n \ge 0$ and $k \ge 0$,
$\overline{R_6^*}(18 \cdot 3^{2k+1} n + (153 \cdot 3^{2k} - 1)/4) \equiv 0 \pmod{128}$. -/
theorem overpartitionNonDivCount_six_lIndex_mod_128 (n k : ℕ) :
    overpartitionNonDivCount 6
      (18 * 3 ^ (2 * k + 1) * n + (153 * 3 ^ (2 * k) - 1) / 4) ≡ 0 [MOD 128] :=
  overpartitionNonDivCount_lIndex_modEq_zero
    (T1Count_lIndex_mod_128 n k) (T2Count_lIndex_mod_128 n k)

/-- Specialization at $k = 0$ of `overpartitionNonDivCount_six_lIndex_mod_128`:
$\overline{R_6^*}(54n + 38) \equiv 0 \pmod{128}$ for all $n \ge 0$. -/
theorem overpartitionNonDivCount_six_fiftyFour_add_thirtyEight_mod_128 (n : ℕ) :
    overpartitionNonDivCount 6 (54 * n + 38) ≡ 0 [MOD 128] :=
  overpartitionNonDivCount_six_lIndex_mod_128 n 0

/-- **Main Theorem 2** (Theorem 1.2 / `\ref{TR36}`, `\eqref{627n1164}` and `\eqref{681n4724}`):
for all $n \ge 0$, $\overline{R_6^*}(27n + 11) \equiv 0 \pmod{64}$ and
$\overline{R_6^*}(81n + 47) \equiv 0 \pmod{24}$. -/
theorem overpartitionNonDivCount_six_congruences_mod_64_and_24 (n : ℕ) :
    overpartitionNonDivCount 6 (27 * n + 11) ≡ 0 [MOD 64] ∧
      overpartitionNonDivCount 6 (81 * n + 47) ≡ 0 [MOD 24] :=
  ⟨overpartitionNonDivCount_six_twentySeven_add_eleven_mod_64 n,
    overpartitionNonDivCount_six_eightyOne_add_fortySeven_mod_24 n⟩

end Papers.arxiv_2508_03927
