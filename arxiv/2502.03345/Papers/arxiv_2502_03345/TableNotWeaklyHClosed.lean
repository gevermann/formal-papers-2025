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
# Figure 5 Non-Weakly-$H$-Closed Ducci Cases on $\mathbb{Z}_m^n$

This module formalizes Figure 5 (`\label{notHclosed_cases}`, lines 604–732) of
`main.tex` (`arXiv:2502.03345v1`), verifying
$\neg\,\mathrm{IsWeaklyHClosed}(m, n) \land \neg\,\mathrm{IsHClosed}(m, n)$ for all 65 valid rows
(31 base rows via `Papers.arxiv_2502_03345.certify_not_weakly_hclosed` plus an auxiliary witness
at
$(m, n) = (23, 16)$ for $85399 = 23 \cdot 3713$, and 34 composite rows via divisor reduction
`m₁ ∣ m`), and establishing compiling counterexamples and repairs for the 4 discrepant rows
$(n, m) \in \{(6, 3), (6, 9), (10, 5), (12, 2)\}$.

## Main declarations

- `Papers.arxiv_2502_03345.not_isWeaklyHClosed_and_not_isHClosed_5_4` through
  `Papers.arxiv_2502_03345.not_isWeaklyHClosed_and_not_isHClosed_7_32`: base non-weakly-$H$-closed
  and
  non-$H$-closed certificates for the 31 valid base rows of Figure 5 and auxiliary $(23, 16)$.
- `Papers.arxiv_2502_03345.not_isWeaklyHClosed_and_not_isHClosed_10_4` through
  `Papers.arxiv_2502_03345.not_isWeaklyHClosed_and_not_isHClosed_279_32`: the 34 composite valid
  rows of
  Figure 5 proved by divisor reduction `m₁ ∣ m`.
- `Papers.arxiv_2502_03345.isWeaklyHClosed_not_isHClosed_3_6`,
  `Papers.arxiv_2502_03345.isWeaklyHClosed_not_isHClosed_9_6`,
  `Papers.arxiv_2502_03345.isWeaklyHClosed_not_isHClosed_5_10`,
  `Papers.arxiv_2502_03345.isWeaklyHClosed_not_isHClosed_2_12`: verified repairs and
  counterexamples for the
  4 discrepant rows of Figure 5.
- `Papers.arxiv_2502_03345.figure5_discrepant_rows_counterexamples`: explicit refutation of
  `¬ IsWeaklyHClosed m n ∧ ¬ IsHClosed m n` for $(n, m) \in \{(6, 3), (6, 9), (10, 5), (12, 2)\}$.

## Source correspondence

- Section 4, Figure 5 (`\label{notHclosed_cases}`, lines 604–732):
  all 65 valid rows (`not_isWeaklyHClosed_and_not_isHClosed_*_*`) and the 4 discrepant rows
  at line 620 (`(6, 3)`), line 623 (`(6, 9)`), line 669 (`(10, 5)`), and line 693 (`(12, 2)`).

## Formalization Notes

- **Figure 5 statement discrepancies (`arXiv:2502.03345v1`,
  lines 620, 623, 669, and 693).** Figure 5 lists $(n, m) \in \{(6, 3), (6, 9), (10, 5), (12, 2)\}$
  as neither $H$-closed nor weakly $H$-closed. Each of these four spaces is in fact weakly
  $H$-closed (and not $H$-closed):
  - $(n, m) = (6, 3)$ (line 620): every $\mathbf{v} \in K(\mathbb{Z}_3^6)$ satisfies
    $D^6(\mathbf{v}) = H^3(\mathbf{v})$ (`isWeaklyHClosed_not_isHClosed_3_6`);
  - $(n, m) = (6, 9)$ (line 623): every $\mathbf{v} \in K(\mathbb{Z}_9^6)$ satisfies
    $D^{18}(\mathbf{v}) = H^3(\mathbf{v})$ (`isWeaklyHClosed_not_isHClosed_9_6`);
  - $(n, m) = (10, 5)$ (line 669): every $\mathbf{v} \in K(\mathbb{Z}_5^{10})$ satisfies
    $D^{20}(\mathbf{v}) = H^5(\mathbf{v})$ (`isWeaklyHClosed_not_isHClosed_5_10`);
  - $(n, m) = (12, 2)$ (line 693): every $\mathbf{v} \in K(\mathbb{Z}_2^{12})$ satisfies
    $D^4(\mathbf{v}) = H^{-4}(\mathbf{v})$ with minimal weak exponent $\alpha = 4$
    (`isWeaklyHClosed_not_isHClosed_2_12`).
-/

@[expose] public section

namespace Papers.arxiv_2502_03345

private lemma not_isWeaklyHClosed_and_not_isHClosed_of_dvd {m₁ m n : ℕ} [NeZero m₁] [NeZero m]
    (hdvd : m₁ ∣ m) (h : ¬ IsWeaklyHClosed m₁ n ∧ ¬ IsHClosed m₁ n) :
    ¬ IsWeaklyHClosed m n ∧ ¬ IsHClosed m n :=
  ⟨not_isWeaklyHClosed_of_dvd hdvd h.1, not_isHClosed_of_dvd hdvd h.2⟩

section BaseValidRows

/-- Figure 5 row $(n, m) = (4, 5)$: $\mathbb{Z}_5^4$ is neither weakly $H$-closed nor
$H$-closed ($L = 1$, $P = 4$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_5_4 :
    ¬ IsWeaklyHClosed 5 4 ∧ ¬ IsHClosed 5 4 :=
  (certify_not_weakly_hclosed 1 4 [2, 2] (by decide)).2

/-- Figure 5 row $(n, m) = (4, 13)$: $\mathbb{Z}_{13}^4$ is neither weakly $H$-closed nor
$H$-closed ($L = 1$, $P = 12$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_13_4 :
    ¬ IsWeaklyHClosed 13 4 ∧ ¬ IsHClosed 13 4 :=
  (certify_not_weakly_hclosed 1 12 [2, 2, 3] (by decide)).2

/-- Figure 5 row $(n, m) = (5, 5)$: $\mathbb{Z}_5^5$ is neither weakly $H$-closed nor
$H$-closed ($L = 0$, $P = 20$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_5_5 :
    ¬ IsWeaklyHClosed 5 5 ∧ ¬ IsHClosed 5 5 :=
  (certify_not_weakly_hclosed 0 20 [2, 2, 5] (by decide)).2

/-- Figure 5 row $(n, m) = (5, 11)$: $\mathbb{Z}_{11}^5$ is neither weakly $H$-closed nor
$H$-closed ($L = 0$, $P = 10$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_11_5 :
    ¬ IsWeaklyHClosed 11 5 ∧ ¬ IsHClosed 11 5 :=
  (certify_not_weakly_hclosed 0 10 [2, 5] (by decide)).2

/-- Figure 5 row $(n, m) = (6, 6)$: $\mathbb{Z}_6^6$ is neither weakly $H$-closed nor
$H$-closed ($L = 3$, $P = 6$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_6_6 :
    ¬ IsWeaklyHClosed 6 6 ∧ ¬ IsHClosed 6 6 :=
  (certify_not_weakly_hclosed 3 6 [2, 3] (by decide)).2

/-- Figure 5 row $(n, m) = (6, 7)$: $\mathbb{Z}_7^6$ is neither weakly $H$-closed nor
$H$-closed ($L = 1$, $P = 6$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_7_6 :
    ¬ IsWeaklyHClosed 7 6 ∧ ¬ IsHClosed 7 6 :=
  (certify_not_weakly_hclosed 1 6 [2, 3] (by decide)).2

/-- Figure 5 row $(n, m) = (6, 12)$: $\mathbb{Z}_{12}^6$ is neither weakly $H$-closed nor
$H$-closed ($L = 3$, $P = 12$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_12_6 :
    ¬ IsWeaklyHClosed 12 6 ∧ ¬ IsHClosed 12 6 :=
  (certify_not_weakly_hclosed 3 12 [2, 2, 3] (by decide)).2

/-- Figure 5 row $(n, m) = (7, 2)$: $\mathbb{Z}_2^7$ is neither weakly $H$-closed nor
$H$-closed ($L = 1$, $P = 7$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_2_7 :
    ¬ IsWeaklyHClosed 2 7 ∧ ¬ IsHClosed 2 7 :=
  (certify_not_weakly_hclosed 1 7 [7] (by decide)).2

/-- Figure 5 row $(n, m) = (7, 7)$: $\mathbb{Z}_7^7$ is neither weakly $H$-closed nor
$H$-closed ($L = 0$, $P = 21$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_7_7 :
    ¬ IsWeaklyHClosed 7 7 ∧ ¬ IsHClosed 7 7 :=
  (certify_not_weakly_hclosed 0 21 [3, 7] (by decide)).2

/-- Figure 5 row $(n, m) = (7, 11)$: $\mathbb{Z}_{11}^7$ is neither weakly $H$-closed nor
$H$-closed ($L = 0$, $P = 1330$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_11_7 :
    ¬ IsWeaklyHClosed 11 7 ∧ ¬ IsHClosed 11 7 :=
  (certify_not_weakly_hclosed 0 1330 [2, 5, 7, 19] (by decide)).2

/-- Figure 5 row $(n, m) = (8, 3)$: $\mathbb{Z}_3^8$ is neither weakly $H$-closed nor
$H$-closed ($L = 1$, $P = 8$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_3_8 :
    ¬ IsWeaklyHClosed 3 8 ∧ ¬ IsHClosed 3 8 :=
  (certify_not_weakly_hclosed 1 8 [2, 2, 2] (by decide)).2

/-- Figure 5 row $(n, m) = (8, 5)$: $\mathbb{Z}_5^8$ is neither weakly $H$-closed nor
$H$-closed ($L = 1$, $P = 24$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_5_8 :
    ¬ IsWeaklyHClosed 5 8 ∧ ¬ IsHClosed 5 8 :=
  (certify_not_weakly_hclosed 1 24 [2, 2, 2, 3] (by decide)).2

/-- Figure 5 row $(n, m) = (8, 11)$: $\mathbb{Z}_{11}^8$ is neither weakly $H$-closed nor
$H$-closed ($L = 1$, $P = 120$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_11_8 :
    ¬ IsWeaklyHClosed 11 8 ∧ ¬ IsHClosed 11 8 :=
  (certify_not_weakly_hclosed 1 120 [2, 2, 2, 3, 5] (by decide)).2

/-- Figure 5 row $(n, m) = (9, 3)$: $\mathbb{Z}_3^9$ is neither weakly $H$-closed nor
$H$-closed ($L = 0$, $P = 18$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_3_9 :
    ¬ IsWeaklyHClosed 3 9 ∧ ¬ IsHClosed 3 9 :=
  (certify_not_weakly_hclosed 0 18 [2, 3, 3] (by decide)).2

/-- Figure 5 row $(n, m) = (10, 10)$: $\mathbb{Z}_{10}^{10}$ is neither weakly $H$-closed nor
$H$-closed ($L = 5$, $P = 60$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_10_10 :
    ¬ IsWeaklyHClosed 10 10 ∧ ¬ IsHClosed 10 10 :=
  (certify_not_weakly_hclosed 5 60 [2, 2, 3, 5] (by decide)).2

/-- Figure 5 row $(n, m) = (10, 11)$: $\mathbb{Z}_{11}^{10}$ is neither weakly $H$-closed nor
$H$-closed ($L = 1$, $P = 10$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_11_10 :
    ¬ IsWeaklyHClosed 11 10 ∧ ¬ IsHClosed 11 10 :=
  (certify_not_weakly_hclosed 1 10 [2, 5] (by decide)).2

/-- Figure 5 row $(n, m) = (11, 3)$: $\mathbb{Z}_3^{11}$ is neither weakly $H$-closed nor
$H$-closed ($L = 0$, $P = 242$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_3_11 :
    ¬ IsWeaklyHClosed 3 11 ∧ ¬ IsHClosed 3 11 :=
  (certify_not_weakly_hclosed 0 242 [2, 11, 11] (by decide)).2

/-- Figure 5 row $(n, m) = (11, 5)$: $\mathbb{Z}_5^{11}$ is neither weakly $H$-closed nor
$H$-closed ($L = 0$, $P = 3124$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_5_11 :
    ¬ IsWeaklyHClosed 5 11 ∧ ¬ IsHClosed 5 11 :=
  (certify_not_weakly_hclosed 0 3124 [2, 2, 11, 71] (by decide)).2

/-- Figure 5 row $(n, m) = (11, 11)$: $\mathbb{Z}_{11}^{11}$ is neither weakly $H$-closed nor
$H$-closed ($L = 0$, $P = 110$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_11_11 :
    ¬ IsWeaklyHClosed 11 11 ∧ ¬ IsHClosed 11 11 :=
  (certify_not_weakly_hclosed 0 110 [2, 5, 11] (by decide)).2

/-- Figure 5 row $(n, m) = (12, 5)$: $\mathbb{Z}_5^{12}$ is neither weakly $H$-closed nor
$H$-closed ($L = 1$, $P = 24$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_5_12 :
    ¬ IsWeaklyHClosed 5 12 ∧ ¬ IsHClosed 5 12 :=
  (certify_not_weakly_hclosed 1 24 [2, 2, 2, 3] (by decide)).2

/-- Figure 5 row $(n, m) = (12, 6)$: $\mathbb{Z}_6^{12}$ is neither weakly $H$-closed nor
$H$-closed ($L = 4$, $P = 24$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_6_12 :
    ¬ IsWeaklyHClosed 6 12 ∧ ¬ IsHClosed 6 12 :=
  (certify_not_weakly_hclosed 4 24 [2, 2, 2, 3] (by decide)).2

/-- Figure 5 row $(n, m) = (12, 7)$: $\mathbb{Z}_7^{12}$ is neither weakly $H$-closed nor
$H$-closed ($L = 1$, $P = 48$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_7_12 :
    ¬ IsWeaklyHClosed 7 12 ∧ ¬ IsHClosed 7 12 :=
  (certify_not_weakly_hclosed 1 48 [2, 2, 2, 2, 3] (by decide)).2

/-- Figure 5 row $(n, m) = (12, 10)$: $\mathbb{Z}_{10}^{12}$ is neither weakly $H$-closed nor
$H$-closed ($L = 4$, $P = 24$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_10_12 :
    ¬ IsWeaklyHClosed 10 12 ∧ ¬ IsHClosed 10 12 :=
  (certify_not_weakly_hclosed 4 24 [2, 2, 2, 3] (by decide)).2

/-- Figure 5 row $(n, m) = (12, 12)$: $\mathbb{Z}_{12}^{12}$ is neither weakly $H$-closed nor
$H$-closed ($L = 6$, $P = 24$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_12_12 :
    ¬ IsWeaklyHClosed 12 12 ∧ ¬ IsHClosed 12 12 :=
  (certify_not_weakly_hclosed 6 24 [2, 2, 2, 3] (by decide)).2

/-- Figure 5 row $(n, m) = (16, 3)$: $\mathbb{Z}_3^{16}$ is neither weakly $H$-closed nor
$H$-closed ($L = 1$, $P = 80$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_3_16 :
    ¬ IsWeaklyHClosed 3 16 ∧ ¬ IsHClosed 3 16 :=
  (certify_not_weakly_hclosed 1 80 [2, 2, 2, 2, 5] (by decide)).2

/-- Figure 5 row $(n, m) = (16, 5)$: $\mathbb{Z}_5^{16}$ is neither weakly $H$-closed nor
$H$-closed ($L = 1$, $P = 624$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_5_16 :
    ¬ IsWeaklyHClosed 5 16 ∧ ¬ IsHClosed 5 16 :=
  (certify_not_weakly_hclosed 1 624 [2, 2, 2, 2, 3, 13] (by decide)).2

/-- Figure 5 row $(n, m) = (16, 7)$: $\mathbb{Z}_7^{16}$ is neither weakly $H$-closed nor
$H$-closed ($L = 1$, $P = 48$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_7_16 :
    ¬ IsWeaklyHClosed 7 16 ∧ ¬ IsHClosed 7 16 :=
  (certify_not_weakly_hclosed 1 48 [2, 2, 2, 2, 3] (by decide)).2

/-- Figure 5 row $(n, m) = (16, 11)$: $\mathbb{Z}_{11}^{16}$ is neither weakly $H$-closed nor
$H$-closed ($L = 1$, $P = 14640$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_11_16 :
    ¬ IsWeaklyHClosed 11 16 ∧ ¬ IsHClosed 11 16 :=
  (certify_not_weakly_hclosed 1 14640 [2, 2, 2, 2, 3, 5, 61] (by decide)).2

/-- Auxiliary base case $(n, m) = (16, 23)$: $\mathbb{Z}_{23}^{16}$ is neither weakly $H$-closed
nor $H$-closed ($L = 1$, $P = 528$), used for Figure 5 row $(16, 85399)$ via $23 \mid 85399$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_23_16 :
    ¬ IsWeaklyHClosed 23 16 ∧ ¬ IsHClosed 23 16 :=
  (certify_not_weakly_hclosed 1 528 [2, 2, 2, 2, 3, 11] (by decide)).2

/-- Figure 5 row $(n, m) = (32, 3)$: $\mathbb{Z}_3^{32}$ is neither weakly $H$-closed nor
$H$-closed ($L = 1$, $P = 6560$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_3_32 :
    ¬ IsWeaklyHClosed 3 32 ∧ ¬ IsHClosed 3 32 :=
  (certify_not_weakly_hclosed 1 6560 [2, 2, 2, 2, 2, 5, 41] (by decide)).2

private def foldMod16 (u : Fin 32 → ZMod 5) (j : Fin 16) : ZMod 5 :=
  u ⟨j.val, by omega⟩ + u ⟨j.val + 16, by omega⟩

private lemma foldMod16_add (u v : Fin 32 → ZMod 5) :
    foldMod16 (u + v) = foldMod16 u + foldMod16 v := by
  ext j; simp only [foldMod16, Pi.add_apply]; exact add_add_add_comm _ _ _ _

private lemma foldMod16_shift (u : Fin 32 → ZMod 5) :
    foldMod16 (shift u) = shift (foldMod16 u) := by
  ext j
  simp only [foldMod16, shift_apply_mk]
  by_cases hj : j.val + 1 < 16
  · have h1 : (j.val + 1) % 32 = j.val + 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (j.val + 16 + 1) % 32 = j.val + 1 + 16 := Nat.mod_eq_of_lt (by omega)
    have h3 : (j.val + 1) % 16 = j.val + 1 := Nat.mod_eq_of_lt hj
    simp only [h1, h2, h3]
  · have hj15 : j.val = 15 := by omega
    simp only [hj15, show (15 + 1) % 32 = 16 from rfl, show (15 + 16 + 1) % 32 = 0 from rfl,
      show (0 : ℕ) + 16 = 16 from rfl]
    rw [add_comm]

private lemma foldMod16_map (u : Fin 32 → ZMod 5) :
    foldMod16 (map u) = map (foldMod16 u) := by
  rw [map_eq_add_shift, foldMod16_add, foldMod16_shift, map_eq_add_shift]

private lemma foldMod16_map_iterate (r : ℕ) (u : Fin 32 → ZMod 5) :
    foldMod16 ((map^[r]) u) = (map^[r]) (foldMod16 u) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', foldMod16_map, ih]

private lemma foldMod16_shift_iterate (r : ℕ) (u : Fin 32 → ZMod 5) :
    foldMod16 ((shift^[r]) u) = (shift^[r]) (foldMod16 u) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', foldMod16_shift, ih]

private lemma foldMod16_shiftZPow (β : ℤ) (u : Fin 32 → ZMod 5) :
    foldMod16 (shiftZPow β u) = shiftZPow β (foldMod16 u) := by
  have h32 : (32 : ℤ) ≠ 0 := by decide
  let r : ℕ := (β % 32).toNat
  have hr : (r : ℤ) = β % 32 := Int.toNat_of_nonneg (Int.emod_nonneg β h32)
  have hmod32 : β ≡ (r : ℤ) [ZMOD 32] := by
    rw [hr]; exact (Int.mod_modEq β 32).symm
  have hmod16 : β ≡ (r : ℤ) [ZMOD 16] := hmod32.of_dvd (by decide)
  rw [shiftZPow_eq_of_modEq hmod32, shiftZPow_eq_of_modEq hmod16,
    shiftZPow_ofNat, shiftZPow_ofNat, foldMod16_shift_iterate]

private lemma foldMod16_basicTuple : foldMod16 (basicTuple 5 32) = basicTuple 5 16 := by
  decide

private lemma fastCoeffMod_5_32_period :
    List.ofFn (fastCoeffMod 5 32 (1 + 390624)) =
      List.ofFn (shiftCoeffMod 5 32 0 (fastCoeffMod 5 32 1)) := by
  decide

private lemma fastCoeffMod_5_32_half :
    List.ofFn (fastCoeffMod 5 32 (1 + 195312)) =
      [3, 3, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0,
       3, 3, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] := by
  decide

private lemma fastCoeffMod_5_32_div3_ne :
    List.ofFn (fastCoeffMod 5 32 (1 + 390624 / 3)) ≠ List.ofFn (fastCoeffMod 5 32 1) := by
  decide

private lemma fastCoeffMod_5_32_div13_ne :
    List.ofFn (fastCoeffMod 5 32 (1 + 390624 / 13)) ≠ List.ofFn (fastCoeffMod 5 32 1) := by
  decide

private lemma fastCoeffMod_5_32_div313_ne :
    List.ofFn (fastCoeffMod 5 32 (1 + 390624 / 313)) ≠ List.ofFn (fastCoeffMod 5 32 1) := by
  decide

private lemma basicTuple_5_32_iterate_period :
    (map^[1 + 390624]) (basicTuple 5 32) = (map^[1]) (basicTuple 5 32) := by
  simpa only [shiftZPow_zero] using
    (shiftCoeffMod_fastCoeffMod_eq 5 1 390624 0).mpr (List.ofFn_inj.mp fastCoeffMod_5_32_period)

private lemma per_basicTuple_5_32 : per (basicTuple 5 32) = 390624 := by
  have hlen : len (basicTuple 5 32) ≤ 1 :=
    len_le_of_iterate_eq (by decide) basicTuple_5_32_iterate_period
  have hprod : ([2, 2, 2, 2, 2, 3, 13, 313] : List ℕ).prod = 390624 := by decide
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp313 : Nat.Prime 313 := prime_of_isPrimeBool (by decide)
  have hprime : ∀ q ∈ ([2, 2, 2, 2, 2, 3, 13, 313] : List ℕ), Nat.Prime q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  by_contra hne
  obtain ⟨q, hq_mem, hq_dvd⟩ := exists_mem_dvd_div_of_dvd_prod hprod hprime
    (per_dvd_of_iterate_eq basicTuple_5_32_iterate_period) hne
  have hq_bt : (map^[1 + 390624 / q]) (basicTuple 5 32) = (map^[1]) (basicTuple 5 32) :=
    (map_iterate_add_eq_iff_per_dvd hlen).mpr hq_dvd
  have hq_f : List.ofFn (fastCoeffMod 5 32 (1 + 390624 / q)) =
      List.ofFn (fastCoeffMod 5 32 1) := by
    have h0 := (shiftCoeffMod_fastCoeffMod_eq 5 1 (390624 / q) 0).mp (by simpa using hq_bt)
    rw [shiftCoeffMod_zero_fastCoeffMod] at h0
    exact congrArg List.ofFn h0
  have hq_cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 313 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem
    omega
  rcases hq_cases with rfl | rfl | rfl | rfl
  · rw [show (390624 / 2 : ℕ) = 195312 from rfl, fastCoeffMod_5_32_half] at hq_f
    exact absurd hq_f (by decide)
  · exact fastCoeffMod_5_32_div3_ne hq_f
  · exact fastCoeffMod_5_32_div13_ne hq_f
  · exact fastCoeffMod_5_32_div313_ne hq_f

private lemma not_isWeaklyHClosed_5_32 : ¬ IsWeaklyHClosed 5 32 := by
  intro hw
  rcases hw (basicTuple 5 32) with ⟨β, hlo, hhi, hne, htc⟩
  have hdvd16 : (16 : ℤ) ∣ β := by
    by_contra hndvd
    have hmem : shiftZPow β (basicTuple 5 32) ∈ transitionComp (basicTuple 5 32) :=
      (transitionComp_eq_iff_mem _ _).mp htc
    rw [mem_transitionComp_iff_exists_iterate_eq] at hmem
    rcases hmem with ⟨a, b, hab⟩
    have hfold : (map^[a]) (basicTuple 5 16) = shiftZPow β ((map^[b]) (basicTuple 5 16)) := by
      have harg := congrArg foldMod16 hab
      rwa [foldMod16_map_iterate, foldMod16_map_iterate, foldMod16_shiftZPow,
        foldMod16_basicTuple, map_iterate_shiftZPow] at harg
    have hr_mod : shiftZPow (β % 16) (basicTuple 5 16) = shiftZPow β (basicTuple 5 16) :=
      shiftZPow_eq_of_modEq (Int.mod_modEq β 16) _
    have htc16 : transitionComp (shiftZPow (β % 16) (basicTuple 5 16)) =
        transitionComp (basicTuple 5 16) := by
      rw [hr_mod, transitionComp_eq_iff_mem, mem_transitionComp_iff_exists_iterate_eq]
      exact ⟨a, b, by rw [map_iterate_shiftZPow, hfold]⟩
    have hmod_ne : β % 16 ≠ 0 := fun h0 ↦ hndvd (Int.dvd_of_emod_eq_zero h0)
    have hnn : 0 ≤ β % 16 := Int.emod_nonneg β (by decide)
    have hlt : β % 16 < 16 := Int.emod_lt_of_pos β (by decide)
    exact not_isWeaklyHClosed_and_not_isHClosed_5_16.1
      ((isWeaklyHClosed_iff_isWeaklyHClosedSeq_basicTuple 5 16).mpr
        ⟨β % 16, by omega, hlt, hmod_ne, htc16⟩)
  have hmod32 : β ≡ 16 [ZMOD 32] := by
    rcases (by omega : β = 16 ∨ β = -16) with rfl | rfl <;> decide
  have htc16 : transitionComp (shiftZPow 16 (basicTuple 5 32)) =
      transitionComp (basicTuple 5 32) := by
    rwa [← shiftZPow_eq_of_modEq hmod32]
  have hlen : len (basicTuple 5 32) ≤ 1 :=
    len_le_of_iterate_eq (by decide) basicTuple_5_32_iterate_period
  let v₀ := (map^[1]) (basicTuple 5 32)
  have hv₀_cyc : v₀ ∈ cycle (basicTuple 5 32) :=
    (mem_cycle_iff_exists_ge_len _ _).mpr ⟨1, hlen, rfl⟩
  have hcyc_v₀ : cycle v₀ = cycle (basicTuple 5 32) := cycle_eq_of_mem_cycle hv₀_cyc
  have hlen_v₀ : len v₀ = 0 := (mem_cycle_self_iff_len_eq_zero v₀).mp (hcyc_v₀.symm ▸ hv₀_cyc)
  have hper_v₀ : per v₀ = 390624 := by
    rw [← cycle_natCard, hcyc_v₀, cycle_natCard, per_basicTuple_5_32]
  rw [transitionComp_eq_iff_mem, mem_transitionComp_iff_cycle_eq] at htc16
  have hsh_mem : shiftZPow 16 v₀ ∈ cycle v₀ := by
    rw [hcyc_v₀, ← htc16, cycle_shiftZPow]; exact Set.mem_image_of_mem _ hv₀_cyc
  rw [mem_cycle_iff_exists_lt_per, hlen_v₀, hper_v₀] at hsh_mem
  rcases hsh_mem with ⟨r, hr_lt, hr_eq⟩
  rw [zero_add] at hr_eq
  have hr2 : (map^[2 * r]) v₀ = v₀ := by
    rw [two_mul, Function.iterate_add_apply, ← hr_eq, map_iterate_shiftZPow, ← hr_eq,
      ← shiftZPow_add]
    exact (shiftZPow_eq_of_modEq (by decide : (16 + 16 : ℤ) ≡ 0 [ZMOD 32]) v₀).trans
      (shiftZPow_zero v₀)
  have hdvd_2r : 390624 ∣ 2 * r :=
    hper_v₀ ▸ per_dvd_of_iterate_eq (α := 0)
      (by simpa only [zero_add, Function.iterate_zero_apply] using hr2)
  have hr_cases : r = 0 ∨ r = 195312 := by omega
  dsimp only [v₀] at hr_eq
  rcases hr_cases with rfl | rfl
  · have h0 : (map^[1 + 0]) (basicTuple 5 32) = shiftZPow 16 ((map^[1]) (basicTuple 5 32)) := by
      simpa only [add_zero, Function.iterate_zero_apply] using hr_eq.symm
    have hf := congrArg List.ofFn ((shiftCoeffMod_fastCoeffMod_eq 5 1 0 16).mp h0)
    exact absurd hf (by decide)
  · have hh : (map^[1 + 195312]) (basicTuple 5 32) =
        shiftZPow 16 ((map^[1]) (basicTuple 5 32)) := by
      rw [add_comm 1 195312, Function.iterate_add_apply, ← hr_eq]
    have hf := congrArg List.ofFn ((shiftCoeffMod_fastCoeffMod_eq 5 1 195312 16).mp hh)
    rw [fastCoeffMod_5_32_half] at hf
    exact absurd hf (by decide)

/-- Figure 5 row $(n, m) = (32, 5)$: $\mathbb{Z}_5^{32}$ is neither weakly $H$-closed nor
$H$-closed ($L = 1$, $P = 390624$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_5_32 :
    ¬ IsWeaklyHClosed 5 32 ∧ ¬ IsHClosed 5 32 :=
  ⟨not_isWeaklyHClosed_5_32, fun hh ↦ not_isWeaklyHClosed_5_32 (hh.isWeaklyHClosed (by decide))⟩

/-- Figure 5 row $(n, m) = (32, 7)$: $\mathbb{Z}_7^{32}$ is neither weakly $H$-closed nor
$H$-closed ($L = 1$, $P = 2400$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_7_32 :
    ¬ IsWeaklyHClosed 7 32 ∧ ¬ IsHClosed 7 32 :=
  (certify_not_weakly_hclosed 1 2400 [2, 2, 2, 2, 2, 3, 5, 5] (by decide)).2

end BaseValidRows

section CompositeValidRows

/-- Figure 5 row $(n, m) = (4, 10)$: $\mathbb{Z}_{10}^4$ is neither weakly $H$-closed nor
$H$-closed, by $5 \mid 10$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_10_4 :
    ¬ IsWeaklyHClosed 10 4 ∧ ¬ IsHClosed 10 4 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨2, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_5_4

/-- Figure 5 row $(n, m) = (5, 10)$: $\mathbb{Z}_{10}^5$ is neither weakly $H$-closed nor
$H$-closed, by $5 \mid 10$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_10_5 :
    ¬ IsWeaklyHClosed 10 5 ∧ ¬ IsHClosed 10 5 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨2, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_5_5

/-- Figure 5 row $(n, m) = (7, 4)$: $\mathbb{Z}_4^7$ is neither weakly $H$-closed nor
$H$-closed, by $2 \mid 4$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_4_7 :
    ¬ IsWeaklyHClosed 4 7 ∧ ¬ IsHClosed 4 7 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨2, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_2_7

/-- Figure 5 row $(n, m) = (7, 6)$: $\mathbb{Z}_6^7$ is neither weakly $H$-closed nor
$H$-closed, by $2 \mid 6$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_6_7 :
    ¬ IsWeaklyHClosed 6 7 ∧ ¬ IsHClosed 6 7 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨3, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_2_7

/-- Figure 5 row $(n, m) = (7, 8)$: $\mathbb{Z}_8^7$ is neither weakly $H$-closed nor
$H$-closed, by $2 \mid 8$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_8_7 :
    ¬ IsWeaklyHClosed 8 7 ∧ ¬ IsHClosed 8 7 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨4, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_2_7

/-- Figure 5 row $(n, m) = (7, 10)$: $\mathbb{Z}_{10}^7$ is neither weakly $H$-closed nor
$H$-closed, by $2 \mid 10$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_10_7 :
    ¬ IsWeaklyHClosed 10 7 ∧ ¬ IsHClosed 10 7 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨5, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_2_7

/-- Figure 5 row $(n, m) = (7, 12)$: $\mathbb{Z}_{12}^7$ is neither weakly $H$-closed nor
$H$-closed, by $2 \mid 12$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_12_7 :
    ¬ IsWeaklyHClosed 12 7 ∧ ¬ IsHClosed 12 7 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨6, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_2_7

/-- Figure 5 row $(n, m) = (8, 6)$: $\mathbb{Z}_6^8$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 6$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_6_8 :
    ¬ IsWeaklyHClosed 6 8 ∧ ¬ IsHClosed 6 8 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨2, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_8

/-- Figure 5 row $(n, m) = (8, 9)$: $\mathbb{Z}_9^8$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 9$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_9_8 :
    ¬ IsWeaklyHClosed 9 8 ∧ ¬ IsHClosed 9 8 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨3, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_8

/-- Figure 5 row $(n, m) = (8, 12)$: $\mathbb{Z}_{12}^8$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 12$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_12_8 :
    ¬ IsWeaklyHClosed 12 8 ∧ ¬ IsHClosed 12 8 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨4, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_8

/-- Figure 5 row $(n, m) = (8, 21)$: $\mathbb{Z}_{21}^8$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 21$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_21_8 :
    ¬ IsWeaklyHClosed 21 8 ∧ ¬ IsHClosed 21 8 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨7, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_8

/-- Figure 5 row $(n, m) = (8, 63)$: $\mathbb{Z}_{63}^8$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 63$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_63_8 :
    ¬ IsWeaklyHClosed 63 8 ∧ ¬ IsHClosed 63 8 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨21, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_8

/-- Figure 5 row $(n, m) = (8, 10)$: $\mathbb{Z}_{10}^8$ is neither weakly $H$-closed nor
$H$-closed, by $5 \mid 10$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_10_8 :
    ¬ IsWeaklyHClosed 10 8 ∧ ¬ IsHClosed 10 8 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨2, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_5_8

/-- Figure 5 row $(n, m) = (9, 6)$: $\mathbb{Z}_6^9$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 6$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_6_9 :
    ¬ IsWeaklyHClosed 6 9 ∧ ¬ IsHClosed 6 9 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨2, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_9

/-- Figure 5 row $(n, m) = (9, 9)$: $\mathbb{Z}_9^9$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 9$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_9_9 :
    ¬ IsWeaklyHClosed 9 9 ∧ ¬ IsHClosed 9 9 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨3, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_9

/-- Figure 5 row $(n, m) = (9, 12)$: $\mathbb{Z}_{12}^9$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 12$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_12_9 :
    ¬ IsWeaklyHClosed 12 9 ∧ ¬ IsHClosed 12 9 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨4, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_9

/-- Figure 5 row $(n, m) = (9, 15)$: $\mathbb{Z}_{15}^9$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 15$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_15_9 :
    ¬ IsWeaklyHClosed 15 9 ∧ ¬ IsHClosed 15 9 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨5, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_9

/-- Figure 5 row $(n, m) = (11, 6)$: $\mathbb{Z}_6^{11}$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 6$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_6_11 :
    ¬ IsWeaklyHClosed 6 11 ∧ ¬ IsHClosed 6 11 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨2, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_11

/-- Figure 5 row $(n, m) = (11, 9)$: $\mathbb{Z}_9^{11}$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 9$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_9_11 :
    ¬ IsWeaklyHClosed 9 11 ∧ ¬ IsHClosed 9 11 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨3, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_11

/-- Figure 5 row $(n, m) = (11, 12)$: $\mathbb{Z}_{12}^{11}$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 12$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_12_11 :
    ¬ IsWeaklyHClosed 12 11 ∧ ¬ IsHClosed 12 11 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨4, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_11

/-- Figure 5 row $(n, m) = (11, 10)$: $\mathbb{Z}_{10}^{11}$ is neither weakly $H$-closed nor
$H$-closed, by $5 \mid 10$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_10_11 :
    ¬ IsWeaklyHClosed 10 11 ∧ ¬ IsHClosed 10 11 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨2, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_5_11

/-- Figure 5 row $(n, m) = (16, 6)$: $\mathbb{Z}_6^{16}$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 6$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_6_16 :
    ¬ IsWeaklyHClosed 6 16 ∧ ¬ IsHClosed 6 16 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨2, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_16

/-- Figure 5 row $(n, m) = (16, 9)$: $\mathbb{Z}_9^{16}$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 9$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_9_16 :
    ¬ IsWeaklyHClosed 9 16 ∧ ¬ IsHClosed 9 16 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨3, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_16

/-- Figure 5 row $(n, m) = (16, 12)$: $\mathbb{Z}_{12}^{16}$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 12$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_12_16 :
    ¬ IsWeaklyHClosed 12 16 ∧ ¬ IsHClosed 12 16 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨4, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_16

/-- Figure 5 row $(n, m) = (16, 93)$: $\mathbb{Z}_{93}^{16}$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 93$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_93_16 :
    ¬ IsWeaklyHClosed 93 16 ∧ ¬ IsHClosed 93 16 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨31, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_16

/-- Figure 5 row $(n, m) = (16, 279)$: $\mathbb{Z}_{279}^{16}$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 279$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_279_16 :
    ¬ IsWeaklyHClosed 279 16 ∧ ¬ IsHClosed 279 16 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨93, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_16

/-- Figure 5 row $(n, m) = (16, 10)$: $\mathbb{Z}_{10}^{16}$ is neither weakly $H$-closed nor
$H$-closed, by $5 \mid 10$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_10_16 :
    ¬ IsWeaklyHClosed 10 16 ∧ ¬ IsHClosed 10 16 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨2, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_5_16

/-- Figure 5 row $(n, m) = (16, 85399)$: $\mathbb{Z}_{85399}^{16}$ is neither weakly $H$-closed nor
$H$-closed, by $23 \mid 85399$ ($85399 = 23 \cdot 3713$). -/
theorem not_isWeaklyHClosed_and_not_isHClosed_85399_16 :
    ¬ IsWeaklyHClosed 85399 16 ∧ ¬ IsHClosed 85399 16 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨3713, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_23_16

/-- Figure 5 row $(n, m) = (32, 6)$: $\mathbb{Z}_6^{32}$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 6$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_6_32 :
    ¬ IsWeaklyHClosed 6 32 ∧ ¬ IsHClosed 6 32 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨2, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_32

/-- Figure 5 row $(n, m) = (32, 9)$: $\mathbb{Z}_9^{32}$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 9$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_9_32 :
    ¬ IsWeaklyHClosed 9 32 ∧ ¬ IsHClosed 9 32 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨3, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_32

/-- Figure 5 row $(n, m) = (32, 12)$: $\mathbb{Z}_{12}^{32}$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 12$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_12_32 :
    ¬ IsWeaklyHClosed 12 32 ∧ ¬ IsHClosed 12 32 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨4, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_32

/-- Figure 5 row $(n, m) = (32, 93)$: $\mathbb{Z}_{93}^{32}$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 93$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_93_32 :
    ¬ IsWeaklyHClosed 93 32 ∧ ¬ IsHClosed 93 32 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨31, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_32

/-- Figure 5 row $(n, m) = (32, 279)$: $\mathbb{Z}_{279}^{32}$ is neither weakly $H$-closed nor
$H$-closed, by $3 \mid 279$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_279_32 :
    ¬ IsWeaklyHClosed 279 32 ∧ ¬ IsHClosed 279 32 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨93, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_3_32

/-- Figure 5 row $(n, m) = (32, 10)$: $\mathbb{Z}_{10}^{32}$ is neither weakly $H$-closed nor
$H$-closed, by $5 \mid 10$. -/
theorem not_isWeaklyHClosed_and_not_isHClosed_10_32 :
    ¬ IsWeaklyHClosed 10 32 ∧ ¬ IsHClosed 10 32 :=
  not_isWeaklyHClosed_and_not_isHClosed_of_dvd ⟨2, rfl⟩
    not_isWeaklyHClosed_and_not_isHClosed_5_32

end CompositeValidRows

section DiscrepantRows

/-- Counterexample and repair for Figure 5 row $(n, m) = (6, 3)$ (line 620): $\mathbb{Z}_3^6$ is
weakly $H$-closed (and not $H$-closed), with $D^6(\mathbf{v}) = H^3(\mathbf{v})$ for every
$\mathbf{v} \in K(\mathbb{Z}_3^6)$ (certified at $L = 3, \alpha = 6, \beta = 3, P = 6$). -/
theorem isWeaklyHClosed_not_isHClosed_3_6 :
    IsWeaklyHClosed 3 6 ∧ ¬ IsHClosed 3 6 ∧
      ∀ v ∈ cycleSubgroup 3 6, (map^[6]) v = shiftZPow 3 v := by
  have hw := certify_weakly_hclosed_row_base (m := 3) (n := 6) 3 (α := 6) (β := 3)
    [2, 3] (by decide)
  have hnh := certify_not_isHClosed (m := 3) (n := 6) 3 6 [2, 3] (by decide)
  exact ⟨hw.1, hnh.2, hw.2.1⟩

/-- Counterexample and repair for Figure 5 row $(n, m) = (6, 9)$ (line 623): $\mathbb{Z}_9^6$ is
weakly $H$-closed (and not $H$-closed), with $D^{18}(\mathbf{v}) = H^3(\mathbf{v})$ for every
$\mathbf{v} \in K(\mathbb{Z}_9^6)$ (certified at $L = 5, \alpha = 18, \beta = 3, P = 18$). -/
theorem isWeaklyHClosed_not_isHClosed_9_6 :
    IsWeaklyHClosed 9 6 ∧ ¬ IsHClosed 9 6 ∧
      ∀ v ∈ cycleSubgroup 9 6, (map^[18]) v = shiftZPow 3 v := by
  have hw := certify_weakly_hclosed_row_base (m := 9) (n := 6) 5 (α := 18) (β := 3)
    [2, 3, 3] (by decide)
  have hnh := certify_not_isHClosed (m := 9) (n := 6) 5 18 [2, 3, 3] (by decide)
  exact ⟨hw.1, hnh.2, hw.2.1⟩

/-- Counterexample and repair for Figure 5 row $(n, m) = (10, 5)$ (line 669): $\mathbb{Z}_5^{10}$ is
weakly $H$-closed (and not $H$-closed), with $D^{20}(\mathbf{v}) = H^5(\mathbf{v})$ for every
$\mathbf{v} \in K(\mathbb{Z}_5^{10})$ (certified at $L = 5, \alpha = 20, \beta = 5, P = 20$). -/
theorem isWeaklyHClosed_not_isHClosed_5_10 :
    IsWeaklyHClosed 5 10 ∧ ¬ IsHClosed 5 10 ∧
      ∀ v ∈ cycleSubgroup 5 10, (map^[20]) v = shiftZPow 5 v := by
  have hw := certify_weakly_hclosed_row_base (m := 5) (n := 10) 5 (α := 20) (β := 5)
    [2, 2, 5] (by decide)
  have hnh := certify_not_isHClosed (m := 5) (n := 10) 5 20 [2, 2, 5] (by decide)
  exact ⟨hw.1, hnh.2, hw.2.1⟩

/-- Counterexample and repair for Figure 5 row $(n, m) = (12, 2)$ (line 693): $\mathbb{Z}_2^{12}$ is
weakly $H$-closed (and not $H$-closed), with $D^4(\mathbf{v}) = H^{-4}(\mathbf{v})$ for every
$\mathbf{v} \in K(\mathbb{Z}_2^{12})$ and minimal weak exponent $\alpha = 4$
(certified at $L = 4, \alpha = 4, \beta = -4, P = 12$). -/
theorem isWeaklyHClosed_not_isHClosed_2_12 :
    IsWeaklyHClosed 2 12 ∧ ¬ IsHClosed 2 12 ∧
      (∀ v ∈ cycleSubgroup 2 12, (map^[4]) v = shiftZPow (-4) v) ∧
      MinimalWeakHClosedExp 2 12 4 := by
  have hw := certify_weakly_hclosed_row_base (m := 2) (n := 12) 4 (α := 4) (β := -4)
    [2, 2] (by decide)
  have hnh := certify_not_isHClosed (m := 2) (n := 12) 4 12 [2, 2, 3] (by decide)
  exact ⟨hw.1, hnh.2, hw.2.1, hw.2.2.2⟩

/-- Direct refutation of Figure 5's `¬ IsWeaklyHClosed m n ∧ ¬ IsHClosed m n` entry for the four
discrepant rows $(n, m) \in \{(6, 3), (6, 9), (10, 5), (12, 2)\}$. -/
theorem figure5_discrepant_rows_counterexamples :
    ¬ (¬ IsWeaklyHClosed 3 6 ∧ ¬ IsHClosed 3 6) ∧
      ¬ (¬ IsWeaklyHClosed 9 6 ∧ ¬ IsHClosed 9 6) ∧
      ¬ (¬ IsWeaklyHClosed 5 10 ∧ ¬ IsHClosed 5 10) ∧
      ¬ (¬ IsWeaklyHClosed 2 12 ∧ ¬ IsHClosed 2 12) :=
  ⟨fun h ↦ h.1 isWeaklyHClosed_not_isHClosed_3_6.1,
    fun h ↦ h.1 isWeaklyHClosed_not_isHClosed_9_6.1,
    fun h ↦ h.1 isWeaklyHClosed_not_isHClosed_5_10.1,
    fun h ↦ h.1 isWeaklyHClosed_not_isHClosed_2_12.1⟩

end DiscrepantRows

end Papers.arxiv_2502_03345
