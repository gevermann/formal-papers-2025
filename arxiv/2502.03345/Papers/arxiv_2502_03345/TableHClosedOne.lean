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
# Figure 3 $H$-Closed Ducci Table ($4 \le n \le 8$)

This module formalizes the $n \in \{4, 5, 6, 7, 8\}$ portion of Figure 3
(`\label{Hclosed_cases}`, `main.tex`, lines 416–475) of Lewis and
Tefft (`arXiv:2502.03345v1`), certifying `Papers.arxiv_2502_03345.IsHClosed m n`, the
cycle-subgroup identity
$D^\alpha(\mathbf{v}) = H^\beta(\mathbf{v})$ on $K(\mathbb{Z}_m^n)$, and the minimal shift
exponent `Papers.arxiv_2502_03345.MinimalHClosedExp m n α` for all 45 valid rows, alongside
counterexamples
and repairs for the two discrepant rows $(4, 21)$ and $(5, 13)$.

## Main declarations

- $n = 4$ valid rows: `Papers.arxiv_2502_03345.hclosed_4_3`,
  `Papers.arxiv_2502_03345.hclosed_4_6`,
  `Papers.arxiv_2502_03345.hclosed_4_7`, `Papers.arxiv_2502_03345.hclosed_4_9`,
  `Papers.arxiv_2502_03345.hclosed_4_11`,
  `Papers.arxiv_2502_03345.hclosed_4_12`, `Papers.arxiv_2502_03345.hclosed_4_14`,
  `Papers.arxiv_2502_03345.hclosed_4_19`,
  `Papers.arxiv_2502_03345.hclosed_4_33`.
- $n = 4$ discrepant row $(4, 21)$: `Papers.arxiv_2502_03345.not_isHClosed_21_4`,
  `Papers.arxiv_2502_03345.counterexampleTupleM21N4`,
  `Papers.arxiv_2502_03345.mem_cycleSubgroup_counterexampleTupleM21N4`,
  `Papers.arxiv_2502_03345.map_iterate_twelve_counterexampleTupleM21N4_ne_shiftZPow_neg_one`,
  `Papers.arxiv_2502_03345.exists_counterexample_hclosed_4_21`,
  `Papers.arxiv_2502_03345.not_forall_cycleSubgroup_hclosed_4_21_literal`,
  `Papers.arxiv_2502_03345.weakly_hclosed_4_21`.
- $n = 5$ valid rows: `Papers.arxiv_2502_03345.hclosed_5_3`,
  `Papers.arxiv_2502_03345.hclosed_5_4`,
  `Papers.arxiv_2502_03345.hclosed_5_6`, `Papers.arxiv_2502_03345.hclosed_5_7`,
  `Papers.arxiv_2502_03345.hclosed_5_8`,
  `Papers.arxiv_2502_03345.hclosed_5_9`, `Papers.arxiv_2502_03345.hclosed_5_12`,
  `Papers.arxiv_2502_03345.hclosed_5_17`,
  `Papers.arxiv_2502_03345.hclosed_5_19`, `Papers.arxiv_2502_03345.hclosed_5_21`,
  `Papers.arxiv_2502_03345.hclosed_5_23`,
  `Papers.arxiv_2502_03345.hclosed_5_29`.
- $n = 5$ discrepant row $(5, 13)$: `Papers.arxiv_2502_03345.mem_cycleSubgroup_basicTuple_13_5`,
  `Papers.arxiv_2502_03345.map_iterate_84_basicTuple_13_5_ne_shiftZPow_neg_two`,
  `Papers.arxiv_2502_03345.exists_counterexample_hclosed_5_13`,
  `Papers.arxiv_2502_03345.not_forall_cycleSubgroup_hclosed_5_13_literal`,
  `Papers.arxiv_2502_03345.hclosed_5_13`, `Papers.arxiv_2502_03345.hclosed_5_13_neg_three`.
- $n = 6$ valid rows: `Papers.arxiv_2502_03345.hclosed_6_5`,
  `Papers.arxiv_2502_03345.hclosed_6_11`,
  `Papers.arxiv_2502_03345.hclosed_6_17`, `Papers.arxiv_2502_03345.hclosed_6_25`,
  `Papers.arxiv_2502_03345.hclosed_6_121`,
  `Papers.arxiv_2502_03345.hclosed_6_125`.
- $n = 7$ valid rows: `Papers.arxiv_2502_03345.hclosed_7_3`,
  `Papers.arxiv_2502_03345.hclosed_7_5`,
  `Papers.arxiv_2502_03345.hclosed_7_9`, `Papers.arxiv_2502_03345.hclosed_7_13`,
  `Papers.arxiv_2502_03345.hclosed_7_15`,
  `Papers.arxiv_2502_03345.hclosed_7_19`, `Papers.arxiv_2502_03345.hclosed_7_27`,
  `Papers.arxiv_2502_03345.hclosed_7_41`.
- $n = 8$ valid rows: `Papers.arxiv_2502_03345.hclosed_8_7`,
  `Papers.arxiv_2502_03345.hclosed_8_23`,
  `Papers.arxiv_2502_03345.hclosed_8_31`, `Papers.arxiv_2502_03345.hclosed_8_47`,
  `Papers.arxiv_2502_03345.hclosed_8_49`,
  `Papers.arxiv_2502_03345.hclosed_8_98`, `Papers.arxiv_2502_03345.hclosed_8_161`,
  `Papers.arxiv_2502_03345.hclosed_8_322`,
  `Papers.arxiv_2502_03345.hclosed_8_2254`, `Papers.arxiv_2502_03345.hclosed_8_3937`.

## Source correspondence

- Section 4, Figure 3, lines 423–430, 432 ($n = 4$):
  `Papers.arxiv_2502_03345.hclosed_4_3`..`Papers.arxiv_2502_03345.hclosed_4_19`,
  `Papers.arxiv_2502_03345.hclosed_4_33`.
- Section 4, Figure 3, line 431 and Figure 4, line 551
  ($(n, m) = (4, 21)$): `Papers.arxiv_2502_03345.not_isHClosed_21_4`,
  `Papers.arxiv_2502_03345.counterexampleTupleM21N4`,
  `Papers.arxiv_2502_03345.mem_cycleSubgroup_counterexampleTupleM21N4`,
  `Papers.arxiv_2502_03345.map_iterate_twelve_counterexampleTupleM21N4_ne_shiftZPow_neg_one`,
  `Papers.arxiv_2502_03345.exists_counterexample_hclosed_4_21`,
  `Papers.arxiv_2502_03345.not_forall_cycleSubgroup_hclosed_4_21_literal`,
  `Papers.arxiv_2502_03345.weakly_hclosed_4_21`.
- Section 4, Figure 3, lines 434–440, 442–446 ($n = 5$):
  `Papers.arxiv_2502_03345.hclosed_5_3`..`Papers.arxiv_2502_03345.hclosed_5_12`,
  `Papers.arxiv_2502_03345.hclosed_5_17`..`Papers.arxiv_2502_03345.hclosed_5_29`.
- Section 4, Figure 3, line 441 ($(n, m) = (5, 13)$):
  `Papers.arxiv_2502_03345.mem_cycleSubgroup_basicTuple_13_5`,
  `Papers.arxiv_2502_03345.map_iterate_84_basicTuple_13_5_ne_shiftZPow_neg_two`,
  `Papers.arxiv_2502_03345.exists_counterexample_hclosed_5_13`,
  `Papers.arxiv_2502_03345.not_forall_cycleSubgroup_hclosed_5_13_literal`,
  `Papers.arxiv_2502_03345.hclosed_5_13`, `Papers.arxiv_2502_03345.hclosed_5_13_neg_three`.
- Section 4, Figure 3, lines 448–453 ($n = 6$):
  `Papers.arxiv_2502_03345.hclosed_6_5`..`Papers.arxiv_2502_03345.hclosed_6_125`.
- Section 4, Figure 3, lines 455–462 ($n = 7$):
  `Papers.arxiv_2502_03345.hclosed_7_3`..`Papers.arxiv_2502_03345.hclosed_7_41`.
- Section 4, Figure 3, lines 464–473 ($n = 8$):
  `Papers.arxiv_2502_03345.hclosed_8_7`..`Papers.arxiv_2502_03345.hclosed_8_3937`.

## Formalization Notes

- **Figure 3 row $(4, 21)$ (`arXiv:2502.03345v1`, line 431).** Figure 3 lists $(4, 21)$ as
  $H$-closed with $D^{12}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{21}^4)$, whereas
  Figure 4 (line 551) classifies $(4, 21)$ as weakly $H$-closed (not $H$-closed) with
  $D^{12}(\mathbf{v}) = H^2(\mathbf{v})$. In fact $\mathbb{Z}_{21}^4$ is not $H$-closed
  (`not_isHClosed_21_4`), $(0, 0, 1, 1) \in K(\mathbb{Z}_{21}^4)$ satisfies
  $D^{12}(0, 0, 1, 1) = H^2(0, 0, 1, 1) \ne H^{-1}(0, 0, 1, 1)$
  (`counterexampleTupleM21N4`, `mem_cycleSubgroup_counterexampleTupleM21N4`,
  `map_iterate_twelve_counterexampleTupleM21N4_ne_shiftZPow_neg_one`), and the repaired Figure 4
  weak-$H$-closed statement holds with minimal exponent $12$ (`weakly_hclosed_4_21`).
- **Figure 3 row $(5, 13)$ (`arXiv:2502.03345v1`, line 441).** Figure 3 writes
  $D^{84}(\mathbf{v}) = H^{-2}(\mathbf{v})$ for $\mathbf{v} \in K(\mathbb{Z}_{13}^5)$. For the
  basic tuple $(0, 0, 0, 0, 1) \in K(\mathbb{Z}_{13}^5)$,
  $D^{84}(0, 0, 0, 0, 1) = H^2(0, 0, 0, 0, 1) = H^{-3}(0, 0, 0, 0, 1) \ne H^{-2}(0, 0, 0, 0, 1)$
  (`exists_counterexample_hclosed_5_13`, `not_forall_cycleSubgroup_hclosed_5_13_literal`). With
  shift $\beta = 2$ (equivalently $\beta = -3$), $\mathbb{Z}_{13}^5$ is $H$-closed with minimal
  exponent $84$ (`hclosed_5_13`, `hclosed_5_13_neg_three`).
-/

@[expose] public section

namespace Papers.arxiv_2502_03345

section LengthFour

/-- $\mathbb{Z}_3^4$ is $H$-closed with minimal shift exponent $\alpha = 2$, and every
$\mathbf{v} \in K(\mathbb{Z}_3^4)$ satisfies $D^2(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_4_3 :
    IsHClosed 3 4 ∧ (∀ v ∈ cycleSubgroup 3 4, (map^[2]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 3 4 2 :=
  certify_hclosed_row 1 [2] (by decide)

/-- $\mathbb{Z}_6^4$ is $H$-closed with minimal shift exponent $\alpha = 2$, and every
$\mathbf{v} \in K(\mathbb{Z}_6^4)$ satisfies $D^2(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_4_6 :
    IsHClosed 6 4 ∧ (∀ v ∈ cycleSubgroup 6 4, (map^[2]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 6 4 2 :=
  certify_hclosed_row 4 [2] (by decide)

/-- $\mathbb{Z}_7^4$ is $H$-closed with minimal shift exponent $\alpha = 6$, and every
$\mathbf{v} \in K(\mathbb{Z}_7^4)$ satisfies $D^6(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_4_7 :
    IsHClosed 7 4 ∧ (∀ v ∈ cycleSubgroup 7 4, (map^[6]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 7 4 6 :=
  certify_hclosed_row 1 [2, 3] (by decide)

/-- $\mathbb{Z}_9^4$ is $H$-closed with minimal shift exponent $\alpha = 6$, and every
$\mathbf{v} \in K(\mathbb{Z}_9^4)$ satisfies $D^6(\mathbf{v}) = H(\mathbf{v})$. -/
theorem hclosed_4_9 :
    IsHClosed 9 4 ∧ (∀ v ∈ cycleSubgroup 9 4, (map^[6]) v = shiftZPow 1 v) ∧
      MinimalHClosedExp 9 4 6 :=
  certify_hclosed_row 1 [2, 3] (by decide)

/-- $\mathbb{Z}_{11}^4$ is $H$-closed with minimal shift exponent $\alpha = 10$, and every
$\mathbf{v} \in K(\mathbb{Z}_{11}^4)$ satisfies $D^{10}(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_4_11 :
    IsHClosed 11 4 ∧ (∀ v ∈ cycleSubgroup 11 4, (map^[10]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 11 4 10 :=
  certify_hclosed_row 1 [2, 5] (by decide)

/-- $\mathbb{Z}_{12}^4$ is $H$-closed with minimal shift exponent $\alpha = 2$, and every
$\mathbf{v} \in K(\mathbb{Z}_{12}^4)$ satisfies $D^2(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_4_12 :
    IsHClosed 12 4 ∧ (∀ v ∈ cycleSubgroup 12 4, (map^[2]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 12 4 2 :=
  certify_hclosed_row 6 [2] (by decide)

/-- $\mathbb{Z}_{14}^4$ is $H$-closed with minimal shift exponent $\alpha = 6$, and every
$\mathbf{v} \in K(\mathbb{Z}_{14}^4)$ satisfies $D^6(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_4_14 :
    IsHClosed 14 4 ∧ (∀ v ∈ cycleSubgroup 14 4, (map^[6]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 14 4 6 :=
  certify_hclosed_row 4 [2, 3] (by decide)

/-- $\mathbb{Z}_{19}^4$ is $H$-closed with minimal shift exponent $\alpha = 18$, and every
$\mathbf{v} \in K(\mathbb{Z}_{19}^4)$ satisfies $D^{18}(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_4_19 :
    IsHClosed 19 4 ∧ (∀ v ∈ cycleSubgroup 19 4, (map^[18]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 19 4 18 :=
  certify_hclosed_row 1 [2, 3, 3] (by decide)

/-- $\mathbb{Z}_{33}^4$ is $H$-closed with minimal shift exponent $\alpha = 10$, and every
$\mathbf{v} \in K(\mathbb{Z}_{33}^4)$ satisfies $D^{10}(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_4_33 :
    IsHClosed 33 4 ∧ (∀ v ∈ cycleSubgroup 33 4, (map^[10]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 33 4 10 :=
  certify_hclosed_row 1 [2, 5] (by decide)

end LengthFour

section LengthFourDiscrepancy

/-- $\mathbb{Z}_{21}^4$ is not $H$-closed. -/
theorem not_isHClosed_21_4 : ¬ IsHClosed 21 4 :=
  (certify_not_isHClosed 1 24 [2, 2, 2, 3] (by decide)).2

/-- Counterexample tuple $(0, 0, 1, 1) \in \mathbb{Z}_{21}^4$ refuting $D^{12}(\mathbf{v}) =
H^{-1}(\mathbf{v})$ on $K(\mathbb{Z}_{21}^4)$. -/
def counterexampleTupleM21N4 : Fin 4 → ZMod 21 :=
  ![0, 0, 1, 1]

/-- Definitional equation for `Papers.arxiv_2502_03345.counterexampleTupleM21N4`. -/
lemma counterexampleTupleM21N4_def : counterexampleTupleM21N4 = ![0, 0, 1, 1] :=
  rfl

/-- The counterexample tuple $(0, 0, 1, 1)$ belongs to $K(\mathbb{Z}_{21}^4)$. -/
lemma mem_cycleSubgroup_counterexampleTupleM21N4 :
    counterexampleTupleM21N4 ∈ cycleSubgroup 21 4 := by
  rw [mem_cycleSubgroup_iff_mem_cycle_self, mem_cycle_self_iff_exists_pos_iterate_eq]
  refine ⟨24, by decide, ?_⟩
  rw [counterexampleTupleM21N4_def]
  decide

/-- At $(n, m) = (4, 21)$, $D^{12}(0, 0, 1, 1) \ne H^{-1}(0, 0, 1, 1)$. -/
lemma map_iterate_twelve_counterexampleTupleM21N4_ne_shiftZPow_neg_one :
    (map^[12]) counterexampleTupleM21N4 ≠ shiftZPow (-1) counterexampleTupleM21N4 := by
  have hmod : (-1 : ℤ) ≡ (3 : ℕ) [ZMOD 4] := by decide
  rw [counterexampleTupleM21N4_def, shiftZPow_eq_of_modEq hmod, shiftZPow_ofNat]
  decide

/-- Witness in $K(\mathbb{Z}_{21}^4)$ refuting the literal identity
$D^{12}(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem exists_counterexample_hclosed_4_21 :
    ∃ v ∈ cycleSubgroup 21 4, (map^[12]) v ≠ shiftZPow (-1) v :=
  ⟨counterexampleTupleM21N4, mem_cycleSubgroup_counterexampleTupleM21N4,
    map_iterate_twelve_counterexampleTupleM21N4_ne_shiftZPow_neg_one⟩

/-- Refutation of the universal identity $D^{12}(\mathbf{v}) = H^{-1}(\mathbf{v})$ on
$K(\mathbb{Z}_{21}^4)$. -/
theorem not_forall_cycleSubgroup_hclosed_4_21_literal :
    ¬ (∀ v ∈ cycleSubgroup 21 4, (map^[12]) v = shiftZPow (-1) v) := by
  intro h
  exact map_iterate_twelve_counterexampleTupleM21N4_ne_shiftZPow_neg_one
    (h counterexampleTupleM21N4 mem_cycleSubgroup_counterexampleTupleM21N4)

/-- Repaired classification for $(n, m) = (4, 21)$: $\mathbb{Z}_{21}^4$ is weakly $H$-closed with
minimal shift exponent $\alpha = 12$ and $D^{12}(\mathbf{v}) = H^2(\mathbf{v})$ on
$K(\mathbb{Z}_{21}^4)$. -/
theorem weakly_hclosed_4_21 :
    IsWeaklyHClosed 21 4 ∧ (∀ v ∈ cycleSubgroup 21 4, (map^[12]) v = shiftZPow 2 v) ∧
      MinimalWeakHClosedExp 21 4 12 := by
  have h : IsWeaklyHClosed 21 4 ∧ (∀ v ∈ cycleSubgroup 21 4, (map^[12]) v = shiftZPow 2 v) ∧
      MinimalHClosedExp 21 4 12 ∧ MinimalWeakHClosedExp 21 4 12 :=
    certify_weakly_hclosed_row_base 1 [2, 2, 3] (by decide)
  exact ⟨h.1, h.2.1, h.2.2.2⟩

end LengthFourDiscrepancy

section LengthFive

/-- $\mathbb{Z}_3^5$ is $H$-closed with minimal shift exponent $\alpha = 8$, and every
$\mathbf{v} \in K(\mathbb{Z}_3^5)$ satisfies $D^8(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_5_3 :
    IsHClosed 3 5 ∧ (∀ v ∈ cycleSubgroup 3 5, (map^[8]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 3 5 8 :=
  certify_hclosed_row 0 [2, 2, 2] (by decide)

/-- $\mathbb{Z}_4^5$ is $H$-closed with minimal shift exponent $\alpha = 6$, and every
$\mathbf{v} \in K(\mathbb{Z}_4^5)$ satisfies $D^6(\mathbf{v}) = H^{-2}(\mathbf{v})$. -/
theorem hclosed_5_4 :
    IsHClosed 4 5 ∧ (∀ v ∈ cycleSubgroup 4 5, (map^[6]) v = shiftZPow (-2) v) ∧
      MinimalHClosedExp 4 5 6 :=
  certify_hclosed_row 2 [2, 3] (by decide)

/-- $\mathbb{Z}_6^5$ is $H$-closed with minimal shift exponent $\alpha = 24$, and every
$\mathbf{v} \in K(\mathbb{Z}_6^5)$ satisfies $D^{24}(\mathbf{v}) = H^2(\mathbf{v})$. -/
theorem hclosed_5_6 :
    IsHClosed 6 5 ∧ (∀ v ∈ cycleSubgroup 6 5, (map^[24]) v = shiftZPow 2 v) ∧
      MinimalHClosedExp 6 5 24 :=
  certify_hclosed_row 1 [2, 2, 2, 3] (by decide)

/-- $\mathbb{Z}_7^5$ is $H$-closed with minimal shift exponent $\alpha = 48$, and every
$\mathbf{v} \in K(\mathbb{Z}_7^5)$ satisfies $D^{48}(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_5_7 :
    IsHClosed 7 5 ∧ (∀ v ∈ cycleSubgroup 7 5, (map^[48]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 7 5 48 :=
  certify_hclosed_row 0 [2, 2, 2, 2, 3] (by decide)

/-- $\mathbb{Z}_8^5$ is $H$-closed with minimal shift exponent $\alpha = 12$, and every
$\mathbf{v} \in K(\mathbb{Z}_8^5)$ satisfies $D^{12}(\mathbf{v}) = H(\mathbf{v})$. -/
theorem hclosed_5_8 :
    IsHClosed 8 5 ∧ (∀ v ∈ cycleSubgroup 8 5, (map^[12]) v = shiftZPow 1 v) ∧
      MinimalHClosedExp 8 5 12 :=
  certify_hclosed_row 3 [2, 2, 3] (by decide)

/-- $\mathbb{Z}_9^5$ is $H$-closed with minimal shift exponent $\alpha = 24$, and every
$\mathbf{v} \in K(\mathbb{Z}_9^5)$ satisfies $D^{24}(\mathbf{v}) = H^2(\mathbf{v})$. -/
theorem hclosed_5_9 :
    IsHClosed 9 5 ∧ (∀ v ∈ cycleSubgroup 9 5, (map^[24]) v = shiftZPow 2 v) ∧
      MinimalHClosedExp 9 5 24 :=
  certify_hclosed_row 0 [2, 2, 2, 3] (by decide)

/-- $\mathbb{Z}_{12}^5$ is $H$-closed with minimal shift exponent $\alpha = 24$, and every
$\mathbf{v} \in K(\mathbb{Z}_{12}^5)$ satisfies $D^{24}(\mathbf{v}) = H^2(\mathbf{v})$. -/
theorem hclosed_5_12 :
    IsHClosed 12 5 ∧ (∀ v ∈ cycleSubgroup 12 5, (map^[24]) v = shiftZPow 2 v) ∧
      MinimalHClosedExp 12 5 24 :=
  certify_hclosed_row 2 [2, 2, 2, 3] (by decide)

/-- $\mathbb{Z}_{17}^5$ is $H$-closed with minimal shift exponent $\alpha = 72$, and every
$\mathbf{v} \in K(\mathbb{Z}_{17}^5)$ satisfies $D^{72}(\mathbf{v}) = H(\mathbf{v})$. -/
theorem hclosed_5_17 :
    IsHClosed 17 5 ∧ (∀ v ∈ cycleSubgroup 17 5, (map^[72]) v = shiftZPow 1 v) ∧
      MinimalHClosedExp 17 5 72 :=
  certify_hclosed_row 0 [2, 2, 2, 3, 3] (by decide)

/-- $\mathbb{Z}_{19}^5$ is $H$-closed with minimal shift exponent $\alpha = 18$, and every
$\mathbf{v} \in K(\mathbb{Z}_{19}^5)$ satisfies $D^{18}(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_5_19 :
    IsHClosed 19 5 ∧ (∀ v ∈ cycleSubgroup 19 5, (map^[18]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 19 5 18 :=
  certify_hclosed_row 0 [2, 3, 3] (by decide)

/-- $\mathbb{Z}_{21}^5$ is $H$-closed with minimal shift exponent $\alpha = 48$, and every
$\mathbf{v} \in K(\mathbb{Z}_{21}^5)$ satisfies $D^{48}(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_5_21 :
    IsHClosed 21 5 ∧ (∀ v ∈ cycleSubgroup 21 5, (map^[48]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 21 5 48 :=
  certify_hclosed_row 0 [2, 2, 2, 2, 3] (by decide)

/-- $\mathbb{Z}_{23}^5$ is $H$-closed with minimal shift exponent $\alpha = 528$, and every
$\mathbf{v} \in K(\mathbb{Z}_{23}^5)$ satisfies $D^{528}(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_5_23 :
    IsHClosed 23 5 ∧ (∀ v ∈ cycleSubgroup 23 5, (map^[528]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 23 5 528 :=
  certify_hclosed_row 0 [2, 2, 2, 2, 3, 11] (by decide)

/-- $\mathbb{Z}_{29}^5$ is $H$-closed with minimal shift exponent $\alpha = 28$, and every
$\mathbf{v} \in K(\mathbb{Z}_{29}^5)$ satisfies $D^{28}(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_5_29 :
    IsHClosed 29 5 ∧ (∀ v ∈ cycleSubgroup 29 5, (map^[28]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 29 5 28 :=
  certify_hclosed_row 0 [2, 2, 7] (by decide)

end LengthFive

section LengthFiveDiscrepancy

/-- The basic tuple $(0, 0, 0, 0, 1)$ belongs to $K(\mathbb{Z}_{13}^5)$. -/
lemma mem_cycleSubgroup_basicTuple_13_5 :
    basicTuple 13 5 ∈ cycleSubgroup 13 5 := by
  rw [mem_cycleSubgroup_iff_mem_cycle_self, mem_cycle_self_iff_exists_pos_iterate_eq]
  refine ⟨420, by decide, ?_⟩
  simpa only [zero_add, Function.iterate_zero_apply, shiftZPow_zero] using
    (shiftCoeffMod_fastCoeffMod_eq 13 0 420 0).mpr (by decide)

/-- At $(n, m) = (5, 13)$, $D^{84}(0, 0, 0, 0, 1) \ne H^{-2}(0, 0, 0, 0, 1)$. -/
lemma map_iterate_84_basicTuple_13_5_ne_shiftZPow_neg_two :
    (map^[84]) (basicTuple 13 5) ≠ shiftZPow (-2) (basicTuple 13 5) := by
  have hne : fastCoeffMod 13 5 (0 + 84) ≠ shiftCoeffMod 13 5 (-2) (fastCoeffMod 13 5 0) := by
    decide
  simpa only [zero_add, Function.iterate_zero_apply] using
    mt (shiftCoeffMod_fastCoeffMod_eq 13 0 84 (-2)).mp hne

/-- Witness in $K(\mathbb{Z}_{13}^5)$ refuting the literal identity
$D^{84}(\mathbf{v}) = H^{-2}(\mathbf{v})$. -/
theorem exists_counterexample_hclosed_5_13 :
    ∃ v ∈ cycleSubgroup 13 5, (map^[84]) v ≠ shiftZPow (-2) v :=
  ⟨basicTuple 13 5, mem_cycleSubgroup_basicTuple_13_5,
    map_iterate_84_basicTuple_13_5_ne_shiftZPow_neg_two⟩

/-- Refutation of the universal identity $D^{84}(\mathbf{v}) = H^{-2}(\mathbf{v})$ on
$K(\mathbb{Z}_{13}^5)$. -/
theorem not_forall_cycleSubgroup_hclosed_5_13_literal :
    ¬ (∀ v ∈ cycleSubgroup 13 5, (map^[84]) v = shiftZPow (-2) v) := by
  intro h
  exact map_iterate_84_basicTuple_13_5_ne_shiftZPow_neg_two
    (h (basicTuple 13 5) mem_cycleSubgroup_basicTuple_13_5)

/-- Repaired row $(5, 13)$: $\mathbb{Z}_{13}^5$ is $H$-closed with minimal shift exponent
$\alpha = 84$, and every $\mathbf{v} \in K(\mathbb{Z}_{13}^5)$ satisfies
$D^{84}(\mathbf{v}) = H^2(\mathbf{v})$. -/
theorem hclosed_5_13 :
    IsHClosed 13 5 ∧ (∀ v ∈ cycleSubgroup 13 5, (map^[84]) v = shiftZPow 2 v) ∧
      MinimalHClosedExp 13 5 84 :=
  certify_hclosed_row 0 [2, 2, 3, 7] (by decide)

/-- Equivalent negative-shift form of `Papers.arxiv_2502_03345.hclosed_5_13`:
$D^{84}(\mathbf{v}) = H^{-3}(\mathbf{v})$ on $K(\mathbb{Z}_{13}^5)$. -/
theorem hclosed_5_13_neg_three :
    IsHClosed 13 5 ∧ (∀ v ∈ cycleSubgroup 13 5, (map^[84]) v = shiftZPow (-3) v) ∧
      MinimalHClosedExp 13 5 84 := by
  refine ⟨hclosed_5_13.1, fun v hv ↦ ?_, hclosed_5_13.2.2⟩
  rw [hclosed_5_13.2.1 v hv]
  exact shiftZPow_eq_of_modEq (by decide : (2 : ℤ) ≡ -3 [ZMOD 5]) v

end LengthFiveDiscrepancy

section LengthSix

/-- $\mathbb{Z}_5^6$ is $H$-closed with minimal shift exponent $\alpha = 4$, and every
$\mathbf{v} \in K(\mathbb{Z}_5^6)$ satisfies $D^4(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_6_5 :
    IsHClosed 5 6 ∧ (∀ v ∈ cycleSubgroup 5 6, (map^[4]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 5 6 4 :=
  certify_hclosed_row 1 [2, 2] (by decide)

/-- $\mathbb{Z}_{11}^6$ is $H$-closed with minimal shift exponent $\alpha = 10$, and every
$\mathbf{v} \in K(\mathbb{Z}_{11}^6)$ satisfies $D^{10}(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_6_11 :
    IsHClosed 11 6 ∧ (∀ v ∈ cycleSubgroup 11 6, (map^[10]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 11 6 10 :=
  certify_hclosed_row 1 [2, 5] (by decide)

/-- $\mathbb{Z}_{17}^6$ is $H$-closed with minimal shift exponent $\alpha = 16$, and every
$\mathbf{v} \in K(\mathbb{Z}_{17}^6)$ satisfies $D^{16}(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_6_17 :
    IsHClosed 17 6 ∧ (∀ v ∈ cycleSubgroup 17 6, (map^[16]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 17 6 16 :=
  certify_hclosed_row 1 [2, 2, 2, 2] (by decide)

/-- $\mathbb{Z}_{25}^6$ is $H$-closed with minimal shift exponent $\alpha = 20$, and every
$\mathbf{v} \in K(\mathbb{Z}_{25}^6)$ satisfies $D^{20}(\mathbf{v}) = H(\mathbf{v})$. -/
theorem hclosed_6_25 :
    IsHClosed 25 6 ∧ (∀ v ∈ cycleSubgroup 25 6, (map^[20]) v = shiftZPow 1 v) ∧
      MinimalHClosedExp 25 6 20 :=
  certify_hclosed_row 1 [2, 2, 5] (by decide)

/-- $\mathbb{Z}_{121}^6$ is $H$-closed with minimal shift exponent $\alpha = 110$, and every
$\mathbf{v} \in K(\mathbb{Z}_{121}^6)$ satisfies $D^{110}(\mathbf{v}) = H(\mathbf{v})$. -/
theorem hclosed_6_121 :
    IsHClosed 121 6 ∧ (∀ v ∈ cycleSubgroup 121 6, (map^[110]) v = shiftZPow 1 v) ∧
      MinimalHClosedExp 121 6 110 :=
  certify_hclosed_row 1 [2, 5, 11] (by decide)

/-- $\mathbb{Z}_{125}^6$ is $H$-closed with minimal shift exponent $\alpha = 100$, and every
$\mathbf{v} \in K(\mathbb{Z}_{125}^6)$ satisfies $D^{100}(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_6_125 :
    IsHClosed 125 6 ∧ (∀ v ∈ cycleSubgroup 125 6, (map^[100]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 125 6 100 :=
  certify_hclosed_row 1 [2, 2, 5, 5] (by decide)

end LengthSix

section LengthSeven

/-- $\mathbb{Z}_3^7$ is $H$-closed with minimal shift exponent $\alpha = 26$, and every
$\mathbf{v} \in K(\mathbb{Z}_3^7)$ satisfies $D^{26}(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_7_3 :
    IsHClosed 3 7 ∧ (∀ v ∈ cycleSubgroup 3 7, (map^[26]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 3 7 26 :=
  certify_hclosed_row 0 [2, 13] (by decide)

/-- $\mathbb{Z}_5^7$ is $H$-closed with minimal shift exponent $\alpha = 124$, and every
$\mathbf{v} \in K(\mathbb{Z}_5^7)$ satisfies $D^{124}(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_7_5 :
    IsHClosed 5 7 ∧ (∀ v ∈ cycleSubgroup 5 7, (map^[124]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 5 7 124 :=
  certify_hclosed_row 0 [2, 2, 31] (by decide)

/-- $\mathbb{Z}_9^7$ is $H$-closed with minimal shift exponent $\alpha = 78$, and every
$\mathbf{v} \in K(\mathbb{Z}_9^7)$ satisfies $D^{78}(\mathbf{v}) = H^{-3}(\mathbf{v})$. -/
theorem hclosed_7_9 :
    IsHClosed 9 7 ∧ (∀ v ∈ cycleSubgroup 9 7, (map^[78]) v = shiftZPow (-3) v) ∧
      MinimalHClosedExp 9 7 78 :=
  certify_hclosed_row 0 [2, 3, 13] (by decide)

/-- $\mathbb{Z}_{13}^7$ is $H$-closed with minimal shift exponent $\alpha = 12$, and every
$\mathbf{v} \in K(\mathbb{Z}_{13}^7)$ satisfies $D^{12}(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_7_13 :
    IsHClosed 13 7 ∧ (∀ v ∈ cycleSubgroup 13 7, (map^[12]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 13 7 12 :=
  certify_hclosed_row 0 [2, 2, 3] (by decide)

/-- $\mathbb{Z}_{15}^7$ is $H$-closed with minimal shift exponent $\alpha = 1612$, and every
$\mathbf{v} \in K(\mathbb{Z}_{15}^7)$ satisfies $D^{1612}(\mathbf{v}) = H(\mathbf{v})$. -/
theorem hclosed_7_15 :
    IsHClosed 15 7 ∧ (∀ v ∈ cycleSubgroup 15 7, (map^[1612]) v = shiftZPow 1 v) ∧
      MinimalHClosedExp 15 7 1612 :=
  certify_hclosed_row 0 [2, 2, 13, 31] (by decide)

/-- $\mathbb{Z}_{19}^7$ is $H$-closed with minimal shift exponent $\alpha = 2286$, and every
$\mathbf{v} \in K(\mathbb{Z}_{19}^7)$ satisfies $D^{2286}(\mathbf{v}) = H^2(\mathbf{v})$. -/
theorem hclosed_7_19 :
    IsHClosed 19 7 ∧ (∀ v ∈ cycleSubgroup 19 7, (map^[2286]) v = shiftZPow 2 v) ∧
      MinimalHClosedExp 19 7 2286 :=
  certify_hclosed_row 0 [2, 3, 3, 127] (by decide)

/-- $\mathbb{Z}_{27}^7$ is $H$-closed with minimal shift exponent $\alpha = 234$, and every
$\mathbf{v} \in K(\mathbb{Z}_{27}^7)$ satisfies $D^{234}(\mathbf{v}) = H^{-2}(\mathbf{v})$. -/
theorem hclosed_7_27 :
    IsHClosed 27 7 ∧ (∀ v ∈ cycleSubgroup 27 7, (map^[234]) v = shiftZPow (-2) v) ∧
      MinimalHClosedExp 27 7 234 :=
  certify_hclosed_row 0 [2, 3, 3, 13] (by decide)

/-- $\mathbb{Z}_{41}^7$ is $H$-closed with minimal shift exponent $\alpha = 40$, and every
$\mathbf{v} \in K(\mathbb{Z}_{41}^7)$ satisfies $D^{40}(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_7_41 :
    IsHClosed 41 7 ∧ (∀ v ∈ cycleSubgroup 41 7, (map^[40]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 41 7 40 :=
  certify_hclosed_row 0 [2, 2, 2, 5] (by decide)

end LengthSeven

section LengthEight

/-- $\mathbb{Z}_7^8$ is $H$-closed with minimal shift exponent $\alpha = 6$, and every
$\mathbf{v} \in K(\mathbb{Z}_7^8)$ satisfies $D^6(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_8_7 :
    IsHClosed 7 8 ∧ (∀ v ∈ cycleSubgroup 7 8, (map^[6]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 7 8 6 :=
  certify_hclosed_row 1 [2, 3] (by decide)

/-- $\mathbb{Z}_{23}^8$ is $H$-closed with minimal shift exponent $\alpha = 22$, and every
$\mathbf{v} \in K(\mathbb{Z}_{23}^8)$ satisfies $D^{22}(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_8_23 :
    IsHClosed 23 8 ∧ (∀ v ∈ cycleSubgroup 23 8, (map^[22]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 23 8 22 :=
  certify_hclosed_row 1 [2, 11] (by decide)

/-- $\mathbb{Z}_{31}^8$ is $H$-closed with minimal shift exponent $\alpha = 30$, and every
$\mathbf{v} \in K(\mathbb{Z}_{31}^8)$ satisfies $D^{30}(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_8_31 :
    IsHClosed 31 8 ∧ (∀ v ∈ cycleSubgroup 31 8, (map^[30]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 31 8 30 :=
  certify_hclosed_row 1 [2, 3, 5] (by decide)

/-- $\mathbb{Z}_{47}^8$ is $H$-closed with minimal shift exponent $\alpha = 46$, and every
$\mathbf{v} \in K(\mathbb{Z}_{47}^8)$ satisfies $D^{46}(\mathbf{v}) = H^{-1}(\mathbf{v})$. -/
theorem hclosed_8_47 :
    IsHClosed 47 8 ∧ (∀ v ∈ cycleSubgroup 47 8, (map^[46]) v = shiftZPow (-1) v) ∧
      MinimalHClosedExp 47 8 46 :=
  certify_hclosed_row 1 [2, 23] (by decide)

/-- $\mathbb{Z}_{49}^8$ is $H$-closed with minimal shift exponent $\alpha = 42$, and every
$\mathbf{v} \in K(\mathbb{Z}_{49}^8)$ satisfies $D^{42}(\mathbf{v}) = H(\mathbf{v})$. -/
theorem hclosed_8_49 :
    IsHClosed 49 8 ∧ (∀ v ∈ cycleSubgroup 49 8, (map^[42]) v = shiftZPow 1 v) ∧
      MinimalHClosedExp 49 8 42 :=
  certify_hclosed_row 1 [2, 3, 7] (by decide)

/-- $\mathbb{Z}_{98}^8$ is $H$-closed with minimal shift exponent $\alpha = 42$, and every
$\mathbf{v} \in K(\mathbb{Z}_{98}^8)$ satisfies $D^{42}(\mathbf{v}) = H(\mathbf{v})$. -/
theorem hclosed_8_98 :
    IsHClosed 98 8 ∧ (∀ v ∈ cycleSubgroup 98 8, (map^[42]) v = shiftZPow 1 v) ∧
      MinimalHClosedExp 98 8 42 :=
  certify_hclosed_row 8 [2, 3, 7] (by decide)

/-- $\mathbb{Z}_{161}^8$ is $H$-closed with minimal shift exponent $\alpha = 66$, and every
$\mathbf{v} \in K(\mathbb{Z}_{161}^8)$ satisfies $D^{66}(\mathbf{v}) = H^{-3}(\mathbf{v})$. -/
theorem hclosed_8_161 :
    IsHClosed 161 8 ∧ (∀ v ∈ cycleSubgroup 161 8, (map^[66]) v = shiftZPow (-3) v) ∧
      MinimalHClosedExp 161 8 66 :=
  certify_hclosed_row 1 [2, 3, 11] (by decide)

/-- $\mathbb{Z}_{322}^8$ is $H$-closed with minimal shift exponent $\alpha = 66$, and every
$\mathbf{v} \in K(\mathbb{Z}_{322}^8)$ satisfies $D^{66}(\mathbf{v}) = H^{-3}(\mathbf{v})$. -/
theorem hclosed_8_322 :
    IsHClosed 322 8 ∧ (∀ v ∈ cycleSubgroup 322 8, (map^[66]) v = shiftZPow (-3) v) ∧
      MinimalHClosedExp 322 8 66 :=
  certify_hclosed_row 8 [2, 3, 11] (by decide)

/-- $\mathbb{Z}_{2254}^8$ is $H$-closed with minimal shift exponent $\alpha = 462$, and every
$\mathbf{v} \in K(\mathbb{Z}_{2254}^8)$ satisfies $D^{462}(\mathbf{v}) = H^3(\mathbf{v})$. -/
theorem hclosed_8_2254 :
    IsHClosed 2254 8 ∧ (∀ v ∈ cycleSubgroup 2254 8, (map^[462]) v = shiftZPow 3 v) ∧
      MinimalHClosedExp 2254 8 462 :=
  certify_hclosed_row 8 [2, 3, 7, 11] (by decide)

/-- $\mathbb{Z}_{3937}^8$ is $H$-closed with minimal shift exponent $\alpha = 630$, and every
$\mathbf{v} \in K(\mathbb{Z}_{3937}^8)$ satisfies $D^{630}(\mathbf{v}) = H^3(\mathbf{v})$. -/
theorem hclosed_8_3937 :
    IsHClosed 3937 8 ∧ (∀ v ∈ cycleSubgroup 3937 8, (map^[630]) v = shiftZPow 3 v) ∧
      MinimalHClosedExp 3937 8 630 :=
  certify_hclosed_row 1 [2, 3, 3, 5, 7] (by decide)

end LengthEight

end Papers.arxiv_2502_03345
