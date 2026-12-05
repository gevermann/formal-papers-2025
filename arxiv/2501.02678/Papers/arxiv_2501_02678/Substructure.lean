module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhsang Sudadama Lieko Liedokto, "Structures
   of (m,n)-seminearring", arXiv:2501.02678 (v1), https://arxiv.org/abs/2501.02678v1, DOI:
   https://doi.org/10.17632/vjf88c86gr.1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.MNSeminearring.Substructure
public import Papers.arxiv_2501_02678.DefsAndExamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Sections 3.2–3.3 Subseminearrings and Ideals (`arXiv:2501.02678v1`)

This module anchors Sections 3.2 and 3.3 of M. S. L. Liedokto,
*Structures of $(m,n)$-seminearring* (`arXiv:2501.02678v1`,
`main.tex`, lines 159–203), connecting the general theory in
`PaperLib.Algebra.MNSeminearring.Substructure` to concrete non-degenerate witnesses on
`ex33Seminearring` (`ℝ × ℝ`):
- Section 3.2 (`\label{lemma-subseminearring}`, lines 160–179):
  - `MNSeminearring.IsSubseminearring`, `MNSeminearring.IsSubseminearring.toMNSeminearring`,
    `MNSeminearring.exists_restricted_mnSeminearring_iff`: characterization of when a nonempty
    subset `A` carries a restricted $t$-$(m, n)$-seminearring structure via closure under `add`
    and `mul` (`\label{lemma-subseminearring}`, lines 163–173).
  - `MNSeminearring.isSubseminearring_iInter`, `MNSeminearring.isSubseminearring_sInter`: any
    nonempty intersection of subseminearrings is a subseminearring (lines 174–179).
- Section 3.3 (`\label{lemma-ideals}`, lines 180–203):
  - `MNSeminearring.IsSlotIdeal`, `MNSeminearring.IsLeftIdeal`, `MNSeminearring.IsRightIdeal`,
    `MNSeminearring.IsIdeal`.
  - `MNSeminearring.isIdeal_iff_add_and_absorb`, `MNSeminearring.isIdeal_iff_add_and_insertAt`:
    characterization of $(m, n)$-ideals (`\label{lemma-ideals}`, lines 188–197).
  - `MNSeminearring.isIdeal_iInter`, `MNSeminearring.isIdeal_sInter`: any nonempty intersection of
    $(m, n)$-ideals is an $(m, n)$-ideal (lines 198–203).

All results hold for arbitrary slot `t : Fin n` (covering left, right, and general
$t$-$(m, n)$-seminearrings, as noted in line 157 of the paper).

## Main declarations

- `Papers.arxiv_2501_02678.ex33_fstZero_isIdeal`:
  `{p : ℝ × ℝ | p.1 = 0}` is a proper two-sided $(2, 3)$-ideal of `ex33Seminearring`.
- `Papers.arxiv_2501_02678.ex33_fstZeroSubseminearring_isSubseminearring`:
  `{p : ℝ × ℝ | p.1 = 0}` is a $(2, 3)$-subseminearring of `ex33Seminearring`.
- `Papers.arxiv_2501_02678.ex33FstZeroSeminearring`:
  concrete restricted left $(2, 3)$-seminearring structure on `{p : ℝ × ℝ | p.1 = 0}`.
- `Papers.arxiv_2501_02678.ex33_sndZero_isSubseminearring_not_isIdeal`:
  `{p : ℝ × ℝ | p.2 = 0}` is a $(2, 3)$-subseminearring of `ex33Seminearring` that is not a
  two-sided $(2, 3)$-ideal.

## Source correspondence

- `main.tex` (`arXiv:2501.02678v1`):
  - Section 3.2 definition & `\label{lemma-subseminearring}` (lines 160–173):
    `MNSeminearring.IsSubseminearring`, `MNSeminearring.IsSubseminearring.toMNSeminearring`,
    `MNSeminearring.exists_restricted_mnSeminearring_iff`.
  - Section 3.2 intersection theorem (lines 174–179): `MNSeminearring.isSubseminearring_iInter`,
    `MNSeminearring.isSubseminearring_sInter`.
  - Section 3.3 definition & `\label{lemma-ideals}` (lines 181–197): `MNSeminearring.IsSlotIdeal`,
    `MNSeminearring.IsLeftIdeal`, `MNSeminearring.IsRightIdeal`, `MNSeminearring.IsIdeal`,
    `MNSeminearring.isIdeal_iff_add_and_absorb`, `MNSeminearring.isIdeal_iff_add_and_insertAt`.
  - Section 3.3 intersection theorem (lines 198–203): `MNSeminearring.isIdeal_iInter`,
    `MNSeminearring.isIdeal_sInter`.

## Formalization Notes

None for Sections 3.2–3.3 (`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2501_02678

open PaperLib
open PaperLib.MNSeminearring

section Witnesses

/-- In `ex33Seminearring` on `ℝ × ℝ`, the subset `{p : ℝ × ℝ | p.1 = 0}` is a proper two-sided
$(2, 3)$-ideal. -/
theorem ex33_fstZero_isIdeal :
    ex33Seminearring.IsIdeal {p : ℝ × ℝ | p.1 = 0} := by
  rw [ex33Seminearring.isIdeal_iff_add_and_absorb ⟨(0, 0), rfl⟩]
  constructor
  · intro a ha
    have h0 : (a 0).1 = 0 := ha 0
    have h1 : (a 1).1 = 0 := ha 1
    rw [ex33Seminearring_add, ex33Add_apply]
    change (a 0).1 + (a 1).1 = 0
    rw [h0, h1, add_zero]
  · intro i b x hx
    have hx0 : x.1 = 0 := hx
    rw [ex33Seminearring_mul, ex33Mul_apply]
    change (PolyadicOp.replaceAt b i x 0).1 * (PolyadicOp.replaceAt b i x 1).1 *
      (PolyadicOp.replaceAt b i x 2).1 = 0
    fin_cases i
    · have h0 : PolyadicOp.replaceAt b 0 x 0 = x := PolyadicOp.replaceAt_self b 0 x
      change (PolyadicOp.replaceAt b 0 x 0).1 * _ * _ = 0
      rw [h0, hx0, zero_mul, zero_mul]
    · have h1 : PolyadicOp.replaceAt b 1 x 1 = x := PolyadicOp.replaceAt_self b 1 x
      change _ * (PolyadicOp.replaceAt b 1 x 1).1 * _ = 0
      rw [h1, hx0, mul_zero, zero_mul]
    · have h2 : PolyadicOp.replaceAt b 2 x 2 = x := PolyadicOp.replaceAt_self b 2 x
      change _ * _ * (PolyadicOp.replaceAt b 2 x 2).1 = 0
      rw [h2, hx0, mul_zero]

/-- In `ex33Seminearring` on `ℝ × ℝ`, the subset `{p : ℝ × ℝ | p.1 = 0}` is a
$(2, 3)$-subseminearring. -/
theorem ex33_fstZeroSubseminearring_isSubseminearring :
    ex33Seminearring.IsSubseminearring {p : ℝ × ℝ | p.1 = 0} :=
  ex33_fstZero_isIdeal.isSubseminearring

/-- Induced restricted left $(2, 3)$-seminearring structure on the proper ideal
`{p : ℝ × ℝ | p.1 = 0}` inside `ex33Seminearring`. -/
def ex33FstZeroSeminearring :
    LeftMNSeminearring {p : ℝ × ℝ | p.1 = 0} 2 3 :=
  ex33_fstZeroSubseminearring_isSubseminearring.toMNSeminearring

/-- `{p : ℝ × ℝ | p.2 = 0}` is a $(2, 3)$-subseminearring of `ex33Seminearring` that is not a
two-sided $(2, 3)$-ideal (witnessed at slot `0` by `g((1, 0), (1, 0), (0, 1)) = (0, 1)`),
separating subseminearrings from ideals. -/
theorem ex33_sndZero_isSubseminearring_not_isIdeal :
    ex33Seminearring.IsSubseminearring {p : ℝ × ℝ | p.2 = 0} ∧
    ¬ ex33Seminearring.IsIdeal {p : ℝ × ℝ | p.2 = 0} := by
  constructor
  · refine ⟨⟨(0, 0), rfl⟩, ?_, ?_⟩
    · intro a ha
      have h0 : (a 0).2 = 0 := ha 0
      have h1 : (a 1).2 = 0 := ha 1
      rw [ex33Seminearring_add, ex33Add_apply]
      change (a 0).2 + (a 1).2 = 0
      rw [h0, h1, add_zero]
    · intro b hb
      have h0 : (b 0).2 = 0 := hb 0
      have h1 : (b 1).2 = 0 := hb 1
      have h2 : (b 2).2 = 0 := hb 2
      rw [ex33Seminearring_mul, ex33Mul_apply]
      change (b 0).2 * (b 1).1 * (b 2).1 + (b 1).2 * (b 2).1 + (b 2).2 = 0
      rw [h0, h1, h2]
      norm_num
  · intro hI
    have hmem := hI.mul_replaceAt_mem 0
      (fun i => match i with | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1))
      (x := (1, 0)) rfl
    rw [ex33Seminearring_mul, ex33Mul_apply] at hmem
    change (PolyadicOp.replaceAt _ 0 (1, 0) 0).2 * _ * _ + _ + _ = 0 at hmem
    simp only [PolyadicOp.replaceAt_self,
      PolyadicOp.replaceAt_of_ne _ _ (by decide : (1 : Fin 3) ≠ 0),
      PolyadicOp.replaceAt_of_ne _ _ (by decide : (2 : Fin 3) ≠ 0)] at hmem
    norm_num at hmem

end Witnesses

end Papers.arxiv_2501_02678
