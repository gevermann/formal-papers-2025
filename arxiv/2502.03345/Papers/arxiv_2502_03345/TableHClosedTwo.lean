module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis and Shannon M. Tefft,
   "Examining $H$-Closed Ducci Sequences on $\mathbb{Z}_m^n$", arXiv:2502.03345 (v1),
   https://arxiv.org/abs/2502.03345. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03345.CirculantCert

/-!
# Figure 3 $H$-Closed Ducci Cases for $n \in \{9, 10, 11, 12, 16, 32\}$

This module certifies all $45$ valid rows of Figure 3 (`\label{Hclosed_cases}`,
`main.tex`, lines 481–535) for tuple lengths
$n \in \{9, 10, 11, 12, 16, 32\}$, and establishes both the counterexample and repaired
certification for the discrepant row `(9, 53)` (line 488), using
`Papers.arxiv_2502_03345.certify_hclosed_row`
and `Papers.arxiv_2502_03345.shiftCoeffMod_fastCoeffMod_eq`.

## Main declarations

- `Papers.arxiv_2502_03345.hclosed_9_2`, `Papers.arxiv_2502_03345.hclosed_9_4`,
  `Papers.arxiv_2502_03345.hclosed_9_5`,
  `Papers.arxiv_2502_03345.hclosed_9_8`, `Papers.arxiv_2502_03345.hclosed_9_10`,
  `Papers.arxiv_2502_03345.hclosed_9_11`,
  `Papers.arxiv_2502_03345.hclosed_9_17`, `Papers.arxiv_2502_03345.hclosed_9_53`: certified $n =
  9$ rows.
- `Papers.arxiv_2502_03345.mem_cycleSubgroup_basicTuple_9_53`,
  `Papers.arxiv_2502_03345.map_iterate_53_basicTuple_9_53_ne`,
  `Papers.arxiv_2502_03345.exists_counterexample_hclosed_9_53`,
  `Papers.arxiv_2502_03345.not_forall_cycleSubgroup_hclosed_9_53`: `(9, 53)` counterexample and
  refutation.
- `Papers.arxiv_2502_03345.hclosed_10_3`, `Papers.arxiv_2502_03345.hclosed_10_7`,
  `Papers.arxiv_2502_03345.hclosed_10_9`,
  `Papers.arxiv_2502_03345.hclosed_10_13`, `Papers.arxiv_2502_03345.hclosed_10_17`,
  `Papers.arxiv_2502_03345.hclosed_10_19`,
  `Papers.arxiv_2502_03345.hclosed_10_29`, `Papers.arxiv_2502_03345.hclosed_10_361`,
  `Papers.arxiv_2502_03345.hclosed_10_841`:
  certified $n = 10$ rows.
- `Papers.arxiv_2502_03345.hclosed_11_2`, `Papers.arxiv_2502_03345.hclosed_11_4`,
  `Papers.arxiv_2502_03345.hclosed_11_7`,
  `Papers.arxiv_2502_03345.hclosed_11_8`, `Papers.arxiv_2502_03345.hclosed_11_13`,
  `Papers.arxiv_2502_03345.hclosed_11_16`,
  `Papers.arxiv_2502_03345.hclosed_11_17`, `Papers.arxiv_2502_03345.hclosed_11_43`,
  `Papers.arxiv_2502_03345.hclosed_11_109`:
  certified $n = 11$ rows.
- `Papers.arxiv_2502_03345.hclosed_12_11`, `Papers.arxiv_2502_03345.hclosed_12_23`,
  `Papers.arxiv_2502_03345.hclosed_12_121`,
  `Papers.arxiv_2502_03345.hclosed_12_529`: certified $n = 12$ rows.
- `Papers.arxiv_2502_03345.hclosed_16_31`, `Papers.arxiv_2502_03345.hclosed_16_47`,
  `Papers.arxiv_2502_03345.hclosed_16_62`,
  `Papers.arxiv_2502_03345.hclosed_16_79`, `Papers.arxiv_2502_03345.hclosed_16_124`,
  `Papers.arxiv_2502_03345.hclosed_16_961`,
  `Papers.arxiv_2502_03345.hclosed_16_1922`, `Papers.arxiv_2502_03345.hclosed_16_3937`,
  `Papers.arxiv_2502_03345.hclosed_16_751967`: certified $n = 16$ rows.
- `Papers.arxiv_2502_03345.hclosed_32_31`, `Papers.arxiv_2502_03345.hclosed_32_62`,
  `Papers.arxiv_2502_03345.hclosed_32_124`,
  `Papers.arxiv_2502_03345.hclosed_32_127`, `Papers.arxiv_2502_03345.hclosed_32_191`,
  `Papers.arxiv_2502_03345.hclosed_32_961`,
  `Papers.arxiv_2502_03345.hclosed_32_1922`: certified $n = 32$ rows.

## Source correspondence

- Section 4, Figure 3, lines 481–488 ($n = 9$):
  `Papers.arxiv_2502_03345.hclosed_9_2`..`Papers.arxiv_2502_03345.hclosed_9_17`,
  `Papers.arxiv_2502_03345.hclosed_9_53`,
  `Papers.arxiv_2502_03345.exists_counterexample_hclosed_9_53`.
- Section 4, Figure 3, lines 490–498 ($n = 10$):
  `Papers.arxiv_2502_03345.hclosed_10_3`..`Papers.arxiv_2502_03345.hclosed_10_841`.
- Section 4, Figure 3, lines 500–508 ($n = 11$):
  `Papers.arxiv_2502_03345.hclosed_11_2`..`Papers.arxiv_2502_03345.hclosed_11_109`.
- Section 4, Figure 3, lines 510–513 ($n = 12$):
  `Papers.arxiv_2502_03345.hclosed_12_11`..`Papers.arxiv_2502_03345.hclosed_12_529`.
- Section 4, Figure 3, lines 515–523 ($n = 16$):
  `Papers.arxiv_2502_03345.hclosed_16_31`..`Papers.arxiv_2502_03345.hclosed_16_751967`.
- Section 4, Figure 3, lines 525–532 ($n = 32$):
  `Papers.arxiv_2502_03345.hclosed_32_31`..`Papers.arxiv_2502_03345.hclosed_32_1922`.

## Formalization Notes

- **Figure 3 row `(9, 53)` exponent discrepancy (`arXiv:2502.03345v1`, line 488).** Line 488
  lists $D^{53}(\mathbf{v}) = H^{-1}(\mathbf{v})$ for $\mathbf{v} \in K(\mathbb{Z}_{53}^9)$.
  For $\mathbf{v} = (0, \dots, 0, 1) \in K(\mathbb{Z}_{53}^9)$
  (`mem_cycleSubgroup_basicTuple_9_53`), we prove $D^{53}(\mathbf{v}) \ne H^{-1}(\mathbf{v})$
  (`map_iterate_53_basicTuple_9_53_ne`, `exists_counterexample_hclosed_9_53`,
  `not_forall_cycleSubgroup_hclosed_9_53`). The true minimal shift exponent on
  $K(\mathbb{Z}_{53}^9)$ is $\alpha = 52$, certified in `hclosed_9_53`.
- **Minor notation slip at `(11, 43)` (line 507).** Line 507 prints $H^{-1}(\mathbf{V})$ with
  uppercase $\mathbf{V}$; `hclosed_11_43` proves the intended identity
  $D^{42}(\mathbf{v}) = H^{-1}(\mathbf{v})$.
-/

@[expose] public section

namespace Papers.arxiv_2502_03345

section Length9

/-- $\mathbb{Z}_2^9$ is $H$-closed with minimal shift exponent $7$ and
$D^7(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_2^9)$. -/
theorem hclosed_9_2 :
    IsHClosed 2 9 ∧ (∀ v ∈ cycleSubgroup 2 9, (map^[7]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 2 9 7 :=
  certify_hclosed_row 1 [7] (by decide)

/-- $\mathbb{Z}_4^9$ is $H$-closed with minimal shift exponent $14$ and
$D^{14}(\mathbf{v}) = H^{-2}(\mathbf{v})$ on $K(\mathbb{Z}_4^9)$. -/
theorem hclosed_9_4 :
    IsHClosed 4 9 ∧ (∀ v ∈ cycleSubgroup 4 9, (map^[14]) v = shiftZPow (-2) v) ∧
      MinimalHClosedExp 4 9 14 :=
  certify_hclosed_row 2 [2, 7] (by decide)

/-- $\mathbb{Z}_5^9$ is $H$-closed with minimal shift exponent $124$ and
$D^{124}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_5^9)$. -/
theorem hclosed_9_5 :
    IsHClosed 5 9 ∧ (∀ v ∈ cycleSubgroup 5 9, (map^[124]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 5 9 124 :=
  certify_hclosed_row 0 [2, 2, 31] (by decide)

/-- $\mathbb{Z}_8^9$ is $H$-closed with minimal shift exponent $28$ and
$D^{28}(\mathbf{v}) = H^{-4}(\mathbf{v})$ on $K(\mathbb{Z}_8^9)$. -/
theorem hclosed_9_8 :
    IsHClosed 8 9 ∧ (∀ v ∈ cycleSubgroup 8 9, (map^[28]) v = shiftZPow (-4) v) ∧
      MinimalHClosedExp 8 9 28 :=
  certify_hclosed_row 3 [2, 2, 7] (by decide)

/-- $\mathbb{Z}_{10}^9$ is $H$-closed with minimal shift exponent $868$ and
$D^{868}(\mathbf{v}) = H^2(\mathbf{v})$ on $K(\mathbb{Z}_{10}^9)$. -/
theorem hclosed_9_10 :
    IsHClosed 10 9 ∧ (∀ v ∈ cycleSubgroup 10 9, (map^[868]) v = shiftZPow 2 v) ∧
      MinimalHClosedExp 10 9 868 :=
  certify_hclosed_row 1 [2, 2, 7, 31] (by decide)

/-- $\mathbb{Z}_{11}^9$ is $H$-closed with minimal shift exponent $1330$ and
$D^{1330}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{11}^9)$. -/
theorem hclosed_9_11 :
    IsHClosed 11 9 ∧ (∀ v ∈ cycleSubgroup 11 9, (map^[1330]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 11 9 1330 :=
  certify_hclosed_row 0 [2, 5, 7, 19] (by decide)

/-- $\mathbb{Z}_{17}^9$ is $H$-closed with minimal shift exponent $16$ and
$D^{16}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{17}^9)$. -/
theorem hclosed_9_17 :
    IsHClosed 17 9 ∧ (∀ v ∈ cycleSubgroup 17 9, (map^[16]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 17 9 16 :=
  certify_hclosed_row 0 [2, 2, 2, 2] (by decide)

/-- In $\mathbb{Z}_{53}^9$, the basic tuple $(0, \dots, 0, 1)$ lies in $K(\mathbb{Z}_{53}^9)$. -/
lemma mem_cycleSubgroup_basicTuple_9_53 : basicTuple 53 9 ∈ cycleSubgroup 53 9 := by
  rw [mem_cycleSubgroup_iff_mem_cycle_self, mem_cycle_self_iff_exists_pos_iterate_eq]
  refine ⟨9 * 52, by decide, ?_⟩
  have hper : fastCoeffMod 53 9 (0 + 9 * 52) = shiftCoeffMod 53 9 0 (fastCoeffMod 53 9 0) := by
    rw [shiftCoeffMod_zero_fastCoeffMod]
    exact List.ofFn_inj.mp (by decide)
  simpa only [zero_add, Function.iterate_zero, id_eq, shiftZPow_zero] using
    (shiftCoeffMod_fastCoeffMod_eq 53 0 (9 * 52) 0).mpr hper

/-- In $\mathbb{Z}_{53}^9$, $D^{53}(0, \dots, 0, 1) \ne H^{-1}(0, \dots, 0, 1)$. -/
lemma map_iterate_53_basicTuple_9_53_ne :
    (map^[53]) (basicTuple 53 9) ≠ shiftZPow (-1) (basicTuple 53 9) := by
  intro h
  have hf := (shiftCoeffMod_fastCoeffMod_eq 53 0 53 (-1)).mp
    (by simpa only [zero_add, Function.iterate_zero, id_eq] using h)
  have hlist : List.ofFn (fastCoeffMod 53 9 (0 + 53)) =
      List.ofFn (shiftCoeffMod 53 9 (-1) (fastCoeffMod 53 9 0)) := congrArg List.ofFn hf
  exact absurd hlist (by decide)

/-- There exists $\mathbf{v} \in K(\mathbb{Z}_{53}^9)$ with
$D^{53}(\mathbf{v}) \ne H^{-1}(\mathbf{v})$. -/
theorem exists_counterexample_hclosed_9_53 :
    ∃ v ∈ cycleSubgroup 53 9, (map^[53]) v ≠ shiftZPow (-1) v :=
  ⟨basicTuple 53 9, mem_cycleSubgroup_basicTuple_9_53, map_iterate_53_basicTuple_9_53_ne⟩

/-- Refutation of $D^{53}(\mathbf{v}) = H^{-1}(\mathbf{v})$ for all
$\mathbf{v} \in K(\mathbb{Z}_{53}^9)$. -/
theorem not_forall_cycleSubgroup_hclosed_9_53 :
    ¬ (∀ v ∈ cycleSubgroup 53 9, (map^[53]) v = shiftZPow (-1) v) := by
  intro h
  exact map_iterate_53_basicTuple_9_53_ne (h _ mem_cycleSubgroup_basicTuple_9_53)

/-- Repaired row `(9, 53)`: $\mathbb{Z}_{53}^9$ is $H$-closed with minimal shift exponent $52$ and
$D^{52}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{53}^9)$. -/
theorem hclosed_9_53 :
    IsHClosed 53 9 ∧ (∀ v ∈ cycleSubgroup 53 9, (map^[52]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 53 9 52 :=
  certify_hclosed_row 0 [2, 2, 13] (by decide)

end Length9

section Length10

/-- $\mathbb{Z}_3^{10}$ is $H$-closed with minimal shift exponent $8$ and
$D^8(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_3^{10})$. -/
theorem hclosed_10_3 :
    IsHClosed 3 10 ∧ (∀ v ∈ cycleSubgroup 3 10, (map^[8]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 3 10 8 :=
  certify_hclosed_row 1 [2, 2, 2] (by decide)

/-- $\mathbb{Z}_7^{10}$ is $H$-closed with minimal shift exponent $48$ and
$D^{48}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_7^{10})$. -/
theorem hclosed_10_7 :
    IsHClosed 7 10 ∧ (∀ v ∈ cycleSubgroup 7 10, (map^[48]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 7 10 48 :=
  certify_hclosed_row 1 [2, 2, 2, 2, 3] (by decide)

/-- $\mathbb{Z}_9^{10}$ is $H$-closed with minimal shift exponent $24$ and
$D^{24}(\mathbf{v}) = H^{-3}(\mathbf{v})$ on $K(\mathbb{Z}_9^{10})$. -/
theorem hclosed_10_9 :
    IsHClosed 9 10 ∧ (∀ v ∈ cycleSubgroup 9 10, (map^[24]) v = shiftZPow (-3) v) ∧
      MinimalHClosedExp 9 10 24 :=
  certify_hclosed_row 1 [2, 2, 2, 3] (by decide)

/-- $\mathbb{Z}_{13}^{10}$ is $H$-closed with minimal shift exponent $168$ and
$D^{168}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{13}^{10})$. -/
theorem hclosed_10_13 :
    IsHClosed 13 10 ∧ (∀ v ∈ cycleSubgroup 13 10, (map^[168]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 13 10 168 :=
  certify_hclosed_row 1 [2, 2, 2, 3, 7] (by decide)

/-- $\mathbb{Z}_{17}^{10}$ is $H$-closed with minimal shift exponent $288$ and
$D^{288}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{17}^{10})$. -/
theorem hclosed_10_17 :
    IsHClosed 17 10 ∧ (∀ v ∈ cycleSubgroup 17 10, (map^[288]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 17 10 288 :=
  certify_hclosed_row 1 [2, 2, 2, 2, 2, 3, 3] (by decide)

/-- $\mathbb{Z}_{19}^{10}$ is $H$-closed with minimal shift exponent $18$ and
$D^{18}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{19}^{10})$. -/
theorem hclosed_10_19 :
    IsHClosed 19 10 ∧ (∀ v ∈ cycleSubgroup 19 10, (map^[18]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 19 10 18 :=
  certify_hclosed_row 1 [2, 3, 3] (by decide)

/-- $\mathbb{Z}_{29}^{10}$ is $H$-closed with minimal shift exponent $28$ and
$D^{28}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{29}^{10})$. -/
theorem hclosed_10_29 :
    IsHClosed 29 10 ∧ (∀ v ∈ cycleSubgroup 29 10, (map^[28]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 29 10 28 :=
  certify_hclosed_row 1 [2, 2, 7] (by decide)

/-- $\mathbb{Z}_{361}^{10}$ is $H$-closed with minimal shift exponent $342$ and
$D^{342}(\mathbf{v}) = H(\mathbf{v})$ on $K(\mathbb{Z}_{361}^{10})$. -/
theorem hclosed_10_361 :
    IsHClosed 361 10 ∧ (∀ v ∈ cycleSubgroup 361 10, (map^[342]) v = shiftZPow 1 v) ∧
      MinimalHClosedExp 361 10 342 :=
  certify_hclosed_row 1 [2, 3, 3, 19] (by decide)

/-- $\mathbb{Z}_{841}^{10}$ is $H$-closed with minimal shift exponent $812$ and
$D^{812}(\mathbf{v}) = H(\mathbf{v})$ on $K(\mathbb{Z}_{841}^{10})$. -/
theorem hclosed_10_841 :
    IsHClosed 841 10 ∧ (∀ v ∈ cycleSubgroup 841 10, (map^[812]) v = shiftZPow 1 v) ∧
      MinimalHClosedExp 841 10 812 :=
  certify_hclosed_row 1 [2, 2, 7, 29] (by decide)

end Length10

section Length11

/-- $\mathbb{Z}_2^{11}$ is $H$-closed with minimal shift exponent $31$ and
$D^{31}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_2^{11})$. -/
theorem hclosed_11_2 :
    IsHClosed 2 11 ∧ (∀ v ∈ cycleSubgroup 2 11, (map^[31]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 2 11 31 :=
  certify_hclosed_row 1 [31] (by decide)

/-- $\mathbb{Z}_4^{11}$ is $H$-closed with minimal shift exponent $62$ and
$D^{62}(\mathbf{v}) = H^{-2}(\mathbf{v})$ on $K(\mathbb{Z}_4^{11})$. -/
theorem hclosed_11_4 :
    IsHClosed 4 11 ∧ (∀ v ∈ cycleSubgroup 4 11, (map^[62]) v = shiftZPow (-2) v) ∧
      MinimalHClosedExp 4 11 62 :=
  certify_hclosed_row 2 [2, 31] (by decide)

/-- $\mathbb{Z}_7^{11}$ is $H$-closed with minimal shift exponent $16806$ and
$D^{16806}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_7^{11})$. -/
theorem hclosed_11_7 :
    IsHClosed 7 11 ∧ (∀ v ∈ cycleSubgroup 7 11, (map^[16806]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 7 11 16806 :=
  certify_hclosed_row 0 [2, 3, 2801] (by decide)

/-- $\mathbb{Z}_8^{11}$ is $H$-closed with minimal shift exponent $124$ and
$D^{124}(\mathbf{v}) = H^{-4}(\mathbf{v})$ on $K(\mathbb{Z}_8^{11})$. -/
theorem hclosed_11_8 :
    IsHClosed 8 11 ∧ (∀ v ∈ cycleSubgroup 8 11, (map^[124]) v = shiftZPow (-4) v) ∧
      MinimalHClosedExp 8 11 124 :=
  certify_hclosed_row 3 [2, 2, 31] (by decide)

/-- $\mathbb{Z}_{13}^{11}$ is $H$-closed with minimal shift exponent $371292$ and
$D^{371292}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{13}^{11})$. -/
theorem hclosed_11_13 :
    IsHClosed 13 11 ∧ (∀ v ∈ cycleSubgroup 13 11, (map^[371292]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 13 11 371292 :=
  certify_hclosed_row 0 [2, 2, 3, 30941] (by decide)

/-- $\mathbb{Z}_{16}^{11}$ is $H$-closed with minimal shift exponent $248$ and
$D^{248}(\mathbf{v}) = H^3(\mathbf{v})$ on $K(\mathbb{Z}_{16}^{11})$. -/
theorem hclosed_11_16 :
    IsHClosed 16 11 ∧ (∀ v ∈ cycleSubgroup 16 11, (map^[248]) v = shiftZPow 3 v) ∧
      MinimalHClosedExp 16 11 248 :=
  certify_hclosed_row 4 [2, 2, 2, 31] (by decide)

/-- $\mathbb{Z}_{17}^{11}$ is $H$-closed with minimal shift exponent $709928$ and
$D^{709928}(\mathbf{v}) = H^5(\mathbf{v})$ on $K(\mathbb{Z}_{17}^{11})$. -/
theorem hclosed_11_17 :
    IsHClosed 17 11 ∧ (∀ v ∈ cycleSubgroup 17 11, (map^[709928]) v = shiftZPow 5 v) ∧
      MinimalHClosedExp 17 11 709928 :=
  certify_hclosed_row 0 [2, 2, 2, 88741] (by decide)

/-- $\mathbb{Z}_{43}^{11}$ is $H$-closed with minimal shift exponent $42$ and
$D^{42}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{43}^{11})$. -/
theorem hclosed_11_43 :
    IsHClosed 43 11 ∧ (∀ v ∈ cycleSubgroup 43 11, (map^[42]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 43 11 42 :=
  certify_hclosed_row 0 [2, 3, 7] (by decide)

/-- $\mathbb{Z}_{109}^{11}$ is $H$-closed with minimal shift exponent $108$ and
$D^{108}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{109}^{11})$. -/
theorem hclosed_11_109 :
    IsHClosed 109 11 ∧ (∀ v ∈ cycleSubgroup 109 11, (map^[108]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 109 11 108 :=
  certify_hclosed_row 0 [2, 2, 3, 3, 3] (by decide)

end Length11

section Length12

/-- $\mathbb{Z}_{11}^{12}$ is $H$-closed with minimal shift exponent $10$ and
$D^{10}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{11}^{12})$. -/
theorem hclosed_12_11 :
    IsHClosed 11 12 ∧ (∀ v ∈ cycleSubgroup 11 12, (map^[10]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 11 12 10 :=
  certify_hclosed_row 1 [2, 5] (by decide)

/-- $\mathbb{Z}_{23}^{12}$ is $H$-closed with minimal shift exponent $22$ and
$D^{22}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{23}^{12})$. -/
theorem hclosed_12_23 :
    IsHClosed 23 12 ∧ (∀ v ∈ cycleSubgroup 23 12, (map^[22]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 23 12 22 :=
  certify_hclosed_row 1 [2, 11] (by decide)

/-- $\mathbb{Z}_{121}^{12}$ is $H$-closed with minimal shift exponent $110$ and
$D^{110}(\mathbf{v}) = H(\mathbf{v})$ on $K(\mathbb{Z}_{121}^{12})$. -/
theorem hclosed_12_121 :
    IsHClosed 121 12 ∧ (∀ v ∈ cycleSubgroup 121 12, (map^[110]) v = shiftZPow 1 v) ∧
      MinimalHClosedExp 121 12 110 :=
  certify_hclosed_row 1 [2, 5, 11] (by decide)

/-- $\mathbb{Z}_{529}^{12}$ is $H$-closed with minimal shift exponent $506$ and
$D^{506}(\mathbf{v}) = H(\mathbf{v})$ on $K(\mathbb{Z}_{529}^{12})$. -/
theorem hclosed_12_529 :
    IsHClosed 529 12 ∧ (∀ v ∈ cycleSubgroup 529 12, (map^[506]) v = shiftZPow 1 v) ∧
      MinimalHClosedExp 529 12 506 :=
  certify_hclosed_row 1 [2, 11, 23] (by decide)

end Length12

section Length16

/-- $\mathbb{Z}_{31}^{16}$ is $H$-closed with minimal shift exponent $30$ and
$D^{30}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{31}^{16})$. -/
theorem hclosed_16_31 :
    IsHClosed 31 16 ∧ (∀ v ∈ cycleSubgroup 31 16, (map^[30]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 31 16 30 :=
  certify_hclosed_row 1 [2, 3, 5] (by decide)

/-- $\mathbb{Z}_{47}^{16}$ is $H$-closed with minimal shift exponent $46$ and
$D^{46}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{47}^{16})$. -/
theorem hclosed_16_47 :
    IsHClosed 47 16 ∧ (∀ v ∈ cycleSubgroup 47 16, (map^[46]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 47 16 46 :=
  certify_hclosed_row 1 [2, 23] (by decide)

/-- $\mathbb{Z}_{62}^{16}$ is $H$-closed with minimal shift exponent $30$ and
$D^{30}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{62}^{16})$. -/
theorem hclosed_16_62 :
    IsHClosed 62 16 ∧ (∀ v ∈ cycleSubgroup 62 16, (map^[30]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 62 16 30 :=
  certify_hclosed_row 16 [2, 3, 5] (by decide)

/-- $\mathbb{Z}_{79}^{16}$ is $H$-closed with minimal shift exponent $78$ and
$D^{78}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{79}^{16})$. -/
theorem hclosed_16_79 :
    IsHClosed 79 16 ∧ (∀ v ∈ cycleSubgroup 79 16, (map^[78]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 79 16 78 :=
  certify_hclosed_row 1 [2, 3, 13] (by decide)

/-- $\mathbb{Z}_{124}^{16}$ is $H$-closed with minimal shift exponent $30$ and
$D^{30}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{124}^{16})$. -/
theorem hclosed_16_124 :
    IsHClosed 124 16 ∧ (∀ v ∈ cycleSubgroup 124 16, (map^[30]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 124 16 30 :=
  certify_hclosed_row 24 [2, 3, 5] (by decide)

/-- $\mathbb{Z}_{961}^{16}$ is $H$-closed with minimal shift exponent $930$ and
$D^{930}(\mathbf{v}) = H(\mathbf{v})$ on $K(\mathbb{Z}_{961}^{16})$. -/
theorem hclosed_16_961 :
    IsHClosed 961 16 ∧ (∀ v ∈ cycleSubgroup 961 16, (map^[930]) v = shiftZPow 1 v) ∧
      MinimalHClosedExp 961 16 930 :=
  certify_hclosed_row 1 [2, 3, 5, 31] (by decide)

/-- $\mathbb{Z}_{1922}^{16}$ is $H$-closed with minimal shift exponent $930$ and
$D^{930}(\mathbf{v}) = H(\mathbf{v})$ on $K(\mathbb{Z}_{1922}^{16})$. -/
theorem hclosed_16_1922 :
    IsHClosed 1922 16 ∧ (∀ v ∈ cycleSubgroup 1922 16, (map^[930]) v = shiftZPow 1 v) ∧
      MinimalHClosedExp 1922 16 930 :=
  certify_hclosed_row 16 [2, 3, 5, 31] (by decide)

/-- $\mathbb{Z}_{3937}^{16}$ is $H$-closed with minimal shift exponent $630$ and
$D^{630}(\mathbf{v}) = H^{-5}(\mathbf{v})$ on $K(\mathbb{Z}_{3937}^{16})$. -/
theorem hclosed_16_3937 :
    IsHClosed 3937 16 ∧ (∀ v ∈ cycleSubgroup 3937 16, (map^[630]) v = shiftZPow (-5) v) ∧
      MinimalHClosedExp 3937 16 630 :=
  certify_hclosed_row 1 [2, 3, 3, 5, 7] (by decide)

/-- $\mathbb{Z}_{751967}^{16}$ is $H$-closed with minimal shift exponent $11970$ and
$D^{11970}(\mathbf{v}) = H(\mathbf{v})$ on $K(\mathbb{Z}_{751967}^{16})$. -/
theorem hclosed_16_751967 :
    IsHClosed 751967 16 ∧ (∀ v ∈ cycleSubgroup 751967 16, (map^[11970]) v = shiftZPow 1 v) ∧
      MinimalHClosedExp 751967 16 11970 :=
  certify_hclosed_row 1 [2, 3, 3, 5, 7, 19] (by decide)

end Length16

section Length32

/-- $\mathbb{Z}_{31}^{32}$ is $H$-closed with minimal shift exponent $30$ and
$D^{30}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{31}^{32})$. -/
theorem hclosed_32_31 :
    IsHClosed 31 32 ∧ (∀ v ∈ cycleSubgroup 31 32, (map^[30]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 31 32 30 :=
  certify_hclosed_row 1 [2, 3, 5] (by decide)

/-- $\mathbb{Z}_{62}^{32}$ is $H$-closed with minimal shift exponent $30$ and
$D^{30}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{62}^{32})$. -/
theorem hclosed_32_62 :
    IsHClosed 62 32 ∧ (∀ v ∈ cycleSubgroup 62 32, (map^[30]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 62 32 30 :=
  certify_hclosed_row 32 [2, 3, 5] (by decide)

/-- $\mathbb{Z}_{124}^{32}$ is $H$-closed with minimal shift exponent $30$ and
$D^{30}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{124}^{32})$. -/
theorem hclosed_32_124 :
    IsHClosed 124 32 ∧ (∀ v ∈ cycleSubgroup 124 32, (map^[30]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 124 32 30 :=
  certify_hclosed_row 48 [2, 3, 5] (by decide)

/-- $\mathbb{Z}_{127}^{32}$ is $H$-closed with minimal shift exponent $126$ and
$D^{126}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{127}^{32})$. -/
theorem hclosed_32_127 :
    IsHClosed 127 32 ∧ (∀ v ∈ cycleSubgroup 127 32, (map^[126]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 127 32 126 :=
  certify_hclosed_row 1 [2, 3, 3, 7] (by decide)

/-- $\mathbb{Z}_{191}^{32}$ is $H$-closed with minimal shift exponent $190$ and
$D^{190}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{191}^{32})$. -/
theorem hclosed_32_191 :
    IsHClosed 191 32 ∧ (∀ v ∈ cycleSubgroup 191 32, (map^[190]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 191 32 190 :=
  certify_hclosed_row 1 [2, 5, 19] (by decide)

/-- $\mathbb{Z}_{961}^{32}$ is $H$-closed with minimal shift exponent $930$ and
$D^{930}(\mathbf{v}) = H(\mathbf{v})$ on $K(\mathbb{Z}_{961}^{32})$. -/
theorem hclosed_32_961 :
    IsHClosed 961 32 ∧ (∀ v ∈ cycleSubgroup 961 32, (map^[930]) v = shiftZPow 1 v) ∧
      MinimalHClosedExp 961 32 930 :=
  certify_hclosed_row 1 [2, 3, 5, 31] (by decide)

/-- $\mathbb{Z}_{1922}^{32}$ is $H$-closed with minimal shift exponent $930$ and
$D^{930}(\mathbf{v}) = H(\mathbf{v})$ on $K(\mathbb{Z}_{1922}^{32})$. -/
theorem hclosed_32_1922 :
    IsHClosed 1922 32 ∧ (∀ v ∈ cycleSubgroup 1922 32, (map^[930]) v = shiftZPow 1 v) ∧
      MinimalHClosedExp 1922 32 930 :=
  certify_hclosed_row 32 [2, 3, 5, 31] (by decide)

end Length32

end Papers.arxiv_2502_03345
