/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjaye Ramgoolam, Michał Studziński,
   "Simple harmonic oscillators from non-semisimple walled Brauer algebras", arXiv:2509.04234
   (v1), https://arxiv.org/abs/2509.04234. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04234.ModifiedDims

import Mathlib.Tactic

/-!
# Modified Dimensions and Dimension-Square Deficits for l = 4

Formalizes Section 5.3 (`l = 4`, `N = m + n - 4`, `L1257–1595`) of `arXiv:2509.04234v1`:
* Shared `l = 4` level-by-level inadmissible path recursion (`2 ≤ m`, `5 ≤ n`).
* Case 5.3.1: `B_N(2, n)` with `N = n - 2` (`5 ≤ n`): 4 modified triples, `stableDim`, `deltaMod`,
  `IsMod`, exact `\eqref{eq:2nN=n-2}` polynomial, and check sequence for `5 ≤ n ≤ 14`.
* Case 5.3.2: `B_N(3, n)` with `N = n - 1` (`5 ≤ n`): 6 modified triples, `stableDim`, `deltaMod`,
  `IsMod`, exact `\eqref{DiagFormula2}` polynomial, and check sequence for `5 ≤ n ≤ 9`.
* Case 5.3.3: General `B_N(m, n)` with `N = m + n - 4` (`5 ≤ m`, `5 ≤ n`): 9 modified triples,
  `stableDim`, `deltaMod`, `IsMod`, sharp repair of `\eqref{DiagFormula}`, Case-1 disproofs of
  both sign readings of printed `\eqref{DiagFormula}` at `(5, 5)` and `(5, 6)`, and check sequence
  for `m = 5`, `5 ≤ n ≤ 14`.
-/

public section

namespace Papers.arxiv_2509_04234

open TauCeti
open scoped Nat

/-! ### 1. General `l = 4` Modified Triples and Stable Dimensions (`L1466–1488`) -/

section L4Triples

/-- Modified triple `γ₁ = (1, [3, 1^{m-4}], [1^{n-1}])` for `l = 4` (`4 ≤ m`, `1 ≤ n`). -/
def l4ModTriple1 (m n : ℕ) (hm : 4 ≤ m) (hn : 1 ≤ n) : BrauerTriple m n :=
  ⟨1, le_min (by omega) (by omega), hookThreeDiagram (m - 4),
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 1)),
    by rw [card_hookThreeDiagram]; omega, by rw [YoungDiagram.card_ofPartition]⟩

/-- Modified triple `γ₂ = (1, [2^2, 1^{m-5}], [1^{n-1}])` for `l = 4` (`5 ≤ m`, `1 ≤ n`). -/
def l4ModTriple2 (m n : ℕ) (hm : 5 ≤ m) (hn : 1 ≤ n) : BrauerTriple m n :=
  ⟨1, le_min (by omega) (by omega), twoColTwoDiagram (m - 5),
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 1)),
    by rw [card_twoColTwoDiagram]; omega, by rw [YoungDiagram.card_ofPartition]⟩

/-- Modified triple `γ₃ = (1, [2, 1^{m-3}], [2, 1^{n-3}])` for `l = 4` (`3 ≤ m`, `3 ≤ n`). -/
def l4ModTriple3 (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) : BrauerTriple m n :=
  ⟨1, le_min (by omega) (by omega), hookTwoDiagram (m - 3), hookTwoDiagram (n - 3),
    by rw [card_hookTwoDiagram]; omega, by rw [card_hookTwoDiagram]; omega⟩

/-- Modified triple `γ₄ = (2, [2, 1^{m-4}], [1^{n-2}])` for `l = 4` (`4 ≤ m`, `2 ≤ n`). -/
def l4ModTriple4 (m n : ℕ) (hm : 4 ≤ m) (hn : 2 ≤ n) : BrauerTriple m n :=
  ⟨2, le_min (by omega) hn, hookTwoDiagram (m - 4),
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 2)),
    by rw [card_hookTwoDiagram]; omega, by rw [YoungDiagram.card_ofPartition]⟩

/-- Modified triple `γ₅ = (1, [1^{m-1}], [3, 1^{n-4}])` for `l = 4` (`1 ≤ m`, `4 ≤ n`). -/
def l4ModTriple5 (m n : ℕ) (hm : 1 ≤ m) (hn : 4 ≤ n) : BrauerTriple m n :=
  ⟨1, le_min hm (by omega), YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 1)),
    hookThreeDiagram (n - 4),
    by rw [YoungDiagram.card_ofPartition], by rw [card_hookThreeDiagram]; omega⟩

/-- Modified triple `γ₆ = (1, [1^{m-1}], [2^2, 1^{n-5}])` for `l = 4` (`1 ≤ m`, `5 ≤ n`). -/
def l4ModTriple6 (m n : ℕ) (hm : 1 ≤ m) (hn : 5 ≤ n) : BrauerTriple m n :=
  ⟨1, le_min hm (by omega), YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 1)),
    twoColTwoDiagram (n - 5),
    by rw [YoungDiagram.card_ofPartition], by rw [card_twoColTwoDiagram]; omega⟩

/-- Modified triple `γ₇ = (2, [1^{m-2}], [2, 1^{n-4}])` for `l = 4` (`2 ≤ m`, `4 ≤ n`). -/
def l4ModTriple7 (m n : ℕ) (hm : 2 ≤ m) (hn : 4 ≤ n) : BrauerTriple m n :=
  ⟨2, le_min hm (by omega), YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 2)),
    hookTwoDiagram (n - 4),
    by rw [YoungDiagram.card_ofPartition], by rw [card_hookTwoDiagram]; omega⟩

/-- Modified triple `γ₈ = (2, [1^{m-2}], [1^{n-2}])` for `l = 4` (`2 ≤ m`, `2 ≤ n`). -/
def l4ModTriple8 (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) : BrauerTriple m n :=
  ⟨2, le_min hm hn, YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 2)),
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 2)),
    by rw [YoungDiagram.card_ofPartition], by rw [YoungDiagram.card_ofPartition]⟩

/-- Modified triple `γ₉ = (3, [1^{m-3}], [1^{n-3}])` for `l = 4` (`3 ≤ m`, `3 ≤ n`). -/
def l4ModTriple9 (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) : BrauerTriple m n :=
  ⟨3, le_min hm hn, YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 3)),
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 3)),
    by rw [YoungDiagram.card_ofPartition], by rw [YoungDiagram.card_ofPartition]⟩

@[simp] theorem l4ModTriple1_k (m n hm hn) : (l4ModTriple1 m n hm hn).k = 1 := by rfl
@[simp] theorem l4ModTriple1_pos (m n hm hn) :
    (l4ModTriple1 m n hm hn).pos = hookThreeDiagram (m - 4) := by rfl
@[simp] theorem l4ModTriple1_neg (m n hm hn) : (l4ModTriple1 m n hm hn).neg =
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 1)) := by rfl
@[simp] theorem l4ModTriple2_k (m n hm hn) : (l4ModTriple2 m n hm hn).k = 1 := by rfl
@[simp] theorem l4ModTriple2_pos (m n hm hn) :
    (l4ModTriple2 m n hm hn).pos = twoColTwoDiagram (m - 5) := by rfl
@[simp] theorem l4ModTriple2_neg (m n hm hn) : (l4ModTriple2 m n hm hn).neg =
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 1)) := by rfl
@[simp] theorem l4ModTriple3_k (m n hm hn) : (l4ModTriple3 m n hm hn).k = 1 := by rfl
@[simp] theorem l4ModTriple3_pos (m n hm hn) :
    (l4ModTriple3 m n hm hn).pos = hookTwoDiagram (m - 3) := by rfl
@[simp] theorem l4ModTriple3_neg (m n hm hn) :
    (l4ModTriple3 m n hm hn).neg = hookTwoDiagram (n - 3) := by rfl
@[simp] theorem l4ModTriple4_k (m n hm hn) : (l4ModTriple4 m n hm hn).k = 2 := by rfl
@[simp] theorem l4ModTriple4_pos (m n hm hn) :
    (l4ModTriple4 m n hm hn).pos = hookTwoDiagram (m - 4) := by rfl
@[simp] theorem l4ModTriple4_neg (m n hm hn) : (l4ModTriple4 m n hm hn).neg =
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 2)) := by rfl
@[simp] theorem l4ModTriple5_k (m n hm hn) : (l4ModTriple5 m n hm hn).k = 1 := by rfl
@[simp] theorem l4ModTriple5_pos (m n hm hn) : (l4ModTriple5 m n hm hn).pos =
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 1)) := by rfl
@[simp] theorem l4ModTriple5_neg (m n hm hn) :
    (l4ModTriple5 m n hm hn).neg = hookThreeDiagram (n - 4) := by rfl
@[simp] theorem l4ModTriple6_k (m n hm hn) : (l4ModTriple6 m n hm hn).k = 1 := by rfl
@[simp] theorem l4ModTriple6_pos (m n hm hn) : (l4ModTriple6 m n hm hn).pos =
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 1)) := by rfl
@[simp] theorem l4ModTriple6_neg (m n hm hn) :
    (l4ModTriple6 m n hm hn).neg = twoColTwoDiagram (n - 5) := by rfl
@[simp] theorem l4ModTriple7_k (m n hm hn) : (l4ModTriple7 m n hm hn).k = 2 := by rfl
@[simp] theorem l4ModTriple7_pos (m n hm hn) : (l4ModTriple7 m n hm hn).pos =
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 2)) := by rfl
@[simp] theorem l4ModTriple7_neg (m n hm hn) :
    (l4ModTriple7 m n hm hn).neg = hookTwoDiagram (n - 4) := by rfl
@[simp] theorem l4ModTriple8_k (m n hm hn) : (l4ModTriple8 m n hm hn).k = 2 := by rfl
@[simp] theorem l4ModTriple8_pos (m n hm hn) : (l4ModTriple8 m n hm hn).pos =
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 2)) := by rfl
@[simp] theorem l4ModTriple8_neg (m n hm hn) : (l4ModTriple8 m n hm hn).neg =
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 2)) := by rfl
@[simp] theorem l4ModTriple9_k (m n hm hn) : (l4ModTriple9 m n hm hn).k = 3 := by rfl
@[simp] theorem l4ModTriple9_pos (m n hm hn) : (l4ModTriple9 m n hm hn).pos =
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 3)) := by rfl
@[simp] theorem l4ModTriple9_neg (m n hm hn) : (l4ModTriple9 m n hm hn).neg =
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 3)) := by rfl

@[simp] theorem ht_l4ModTriple1 (m n hm hn) : ht (l4ModTriple1 m n hm hn) = m + n - 4 := by
  rw [ht_def, l4ModTriple1_pos, l4ModTriple1_neg, colLen_zero_hookThreeDiagram,
    colLen_zero_ofPartition_ones]; omega
@[simp] theorem ht_l4ModTriple2 (m n hm hn) : ht (l4ModTriple2 m n hm hn) = m + n - 4 := by
  rw [ht_def, l4ModTriple2_pos, l4ModTriple2_neg, colLen_zero_twoColTwoDiagram,
    colLen_zero_ofPartition_ones]; omega
@[simp] theorem ht_l4ModTriple3 (m n hm hn) : ht (l4ModTriple3 m n hm hn) = m + n - 4 := by
  rw [ht_def]; simp; omega
@[simp] theorem ht_l4ModTriple4 (m n hm hn) : ht (l4ModTriple4 m n hm hn) = m + n - 5 := by
  rw [ht_def, l4ModTriple4_pos, l4ModTriple4_neg, colLen_zero_hookTwoDiagram,
    colLen_zero_ofPartition_ones]; omega
@[simp] theorem ht_l4ModTriple5 (m n hm hn) : ht (l4ModTriple5 m n hm hn) = m + n - 4 := by
  rw [ht_def, l4ModTriple5_pos, l4ModTriple5_neg, colLen_zero_ofPartition_ones,
    colLen_zero_hookThreeDiagram]; omega
@[simp] theorem ht_l4ModTriple6 (m n hm hn) : ht (l4ModTriple6 m n hm hn) = m + n - 4 := by
  rw [ht_def, l4ModTriple6_pos, l4ModTriple6_neg, colLen_zero_ofPartition_ones,
    colLen_zero_twoColTwoDiagram]; omega
@[simp] theorem ht_l4ModTriple7 (m n hm hn) : ht (l4ModTriple7 m n hm hn) = m + n - 5 := by
  rw [ht_def, l4ModTriple7_pos, l4ModTriple7_neg, colLen_zero_ofPartition_ones,
    colLen_zero_hookTwoDiagram]; omega
@[simp] theorem ht_l4ModTriple8 (m n hm hn) : ht (l4ModTriple8 m n hm hn) = m + n - 4 := by
  simp only [ht_def, l4ModTriple8_pos, l4ModTriple8_neg, colLen_zero_ofPartition_ones]; omega
@[simp] theorem ht_l4ModTriple9 (m n hm hn) : ht (l4ModTriple9 m n hm hn) = m + n - 6 := by
  simp only [ht_def, l4ModTriple9_pos, l4ModTriple9_neg, colLen_zero_ofPartition_ones]; omega

private lemma two_mul_stableDim_k1_onesR {m n : ℕ} (γ : BrauerTriple m n) (hk : γ.k = 1)
    (r : ℕ) (hn : γ.neg = YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)) :
    2 * stableDim γ = m * n * (2 * standardCount γ.pos) := by
  rw [stableDim_eq_choose_mul_standardCount, hk, hn, standardCount_ofPartition_ones]; simp; ring

private lemma two_mul_stableDim_k1_onesL {m n : ℕ} (γ : BrauerTriple m n) (hk : γ.k = 1)
    (r : ℕ) (hp : γ.pos = YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)) :
    2 * stableDim γ = m * n * (2 * standardCount γ.neg) := by
  rw [stableDim_eq_choose_mul_standardCount, hk, hp, standardCount_ofPartition_ones]; simp; ring

private lemma two_mul_stableDim_k2 {m n : ℕ} (γ : BrauerTriple m n) (hk : γ.k = 2) :
    2 * stableDim γ = m * (m - 1) * (n * (n - 1)) * standardCount γ.pos * standardCount γ.neg := by
  rw [stableDim_eq_choose_mul_standardCount, hk, show (2 : ℕ)! = 2 from rfl,
    show 2 * (m.choose 2 * n.choose 2 * 2 * standardCount γ.pos * standardCount γ.neg) =
      (2 * m.choose 2) * (2 * n.choose 2) * standardCount γ.pos * standardCount γ.neg by ring,
    two_mul_choose_two, two_mul_choose_two]

/-- `2 * d_{m, n}(γ₁) = m * n * (m - 2) * (m - 3)` (`L1479`). -/
theorem two_mul_stableDim_l4ModTriple1 (m n : ℕ) (hm : 4 ≤ m) (hn : 1 ≤ n) :
    2 * stableDim (l4ModTriple1 m n hm hn) = m * n * (m - 2) * (m - 3) := by
  rw [two_mul_stableDim_k1_onesR _ rfl _ rfl, l4ModTriple1_pos,
    two_mul_standardCount_hookThreeDiagram, show m - 4 + 2 = m - 2 by omega,
    show m - 4 + 1 = m - 3 by omega]; ring
/-- `d_{m, n}(γ₁) = m * n * (m - 2) * (m - 3) / 2` (`L1479`). -/
theorem stableDim_l4ModTriple1 (m n : ℕ) (hm : 4 ≤ m) (hn : 1 ≤ n) :
    stableDim (l4ModTriple1 m n hm hn) = m * n * (m - 2) * (m - 3) / 2 := by
  have h := two_mul_stableDim_l4ModTriple1 m n hm hn; omega

/-- `2 * d_{m, n}(γ₂) = m * n * (m - 1) * (m - 4)` (`L1480`). -/
theorem two_mul_stableDim_l4ModTriple2 (m n : ℕ) (hm : 5 ≤ m) (hn : 1 ≤ n) :
    2 * stableDim (l4ModTriple2 m n hm hn) = m * n * (m - 1) * (m - 4) := by
  rw [two_mul_stableDim_k1_onesR _ rfl _ rfl, l4ModTriple2_pos,
    two_mul_standardCount_twoColTwoDiagram, show m - 5 + 4 = m - 1 by omega,
    show m - 5 + 1 = m - 4 by omega]; ring
/-- `d_{m, n}(γ₂) = m * n * (m - 1) * (m - 4) / 2` (`L1480`). -/
theorem stableDim_l4ModTriple2 (m n : ℕ) (hm : 5 ≤ m) (hn : 1 ≤ n) :
    stableDim (l4ModTriple2 m n hm hn) = m * n * (m - 1) * (m - 4) / 2 := by
  have h := two_mul_stableDim_l4ModTriple2 m n hm hn; omega

/-- `d_{m, n}(γ₃) = m * n * (m - 2) * (n - 2)` (`L1481`). -/
theorem stableDim_l4ModTriple3 (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    stableDim (l4ModTriple3 m n hm hn) = m * n * (m - 2) * (n - 2) := by
  rw [stableDim_eq_choose_mul_standardCount, l4ModTriple3_k, l4ModTriple3_pos, l4ModTriple3_neg,
    standardCount_hookTwoDiagram, standardCount_hookTwoDiagram]
  simp only [Nat.choose_one_right, Nat.factorial_one, mul_one,
    show m - 3 + 1 = m - 2 by omega, show n - 3 + 1 = n - 2 by omega]

/-- `2 * d_{m, n}(γ₄) = m * n * (m - 3) * (m - 1) * (n - 1)` (`L1482`). -/
theorem two_mul_stableDim_l4ModTriple4 (m n : ℕ) (hm : 4 ≤ m) (hn : 2 ≤ n) :
    2 * stableDim (l4ModTriple4 m n hm hn) = m * n * (m - 3) * (m - 1) * (n - 1) := by
  rw [two_mul_stableDim_k2 _ rfl, l4ModTriple4_pos, l4ModTriple4_neg,
    standardCount_hookTwoDiagram, standardCount_ofPartition_ones,
    show m - 4 + 1 = m - 3 by omega]; ring
/-- `d_{m, n}(γ₄) = m * n * (m - 3) * (m - 1) * (n - 1) / 2` (`L1482`). -/
theorem stableDim_l4ModTriple4 (m n : ℕ) (hm : 4 ≤ m) (hn : 2 ≤ n) :
    stableDim (l4ModTriple4 m n hm hn) = m * n * (m - 3) * (m - 1) * (n - 1) / 2 := by
  have h := two_mul_stableDim_l4ModTriple4 m n hm hn; omega

/-- `2 * d_{m, n}(γ₅) = m * n * (n - 3) * (n - 2)` (`L1483`). -/
theorem two_mul_stableDim_l4ModTriple5 (m n : ℕ) (hm : 1 ≤ m) (hn : 4 ≤ n) :
    2 * stableDim (l4ModTriple5 m n hm hn) = m * n * (n - 3) * (n - 2) := by
  rw [two_mul_stableDim_k1_onesL _ rfl _ rfl, l4ModTriple5_neg,
    two_mul_standardCount_hookThreeDiagram, show n - 4 + 2 = n - 2 by omega,
    show n - 4 + 1 = n - 3 by omega]; ring
/-- `d_{m, n}(γ₅) = m * n * (n - 3) * (n - 2) / 2` (`L1483`). -/
theorem stableDim_l4ModTriple5 (m n : ℕ) (hm : 1 ≤ m) (hn : 4 ≤ n) :
    stableDim (l4ModTriple5 m n hm hn) = m * n * (n - 3) * (n - 2) / 2 := by
  have h := two_mul_stableDim_l4ModTriple5 m n hm hn; omega

/-- `2 * d_{m, n}(γ₆) = m * n * (n - 1) * (n - 4)` (`L1484`). -/
theorem two_mul_stableDim_l4ModTriple6 (m n : ℕ) (hm : 1 ≤ m) (hn : 5 ≤ n) :
    2 * stableDim (l4ModTriple6 m n hm hn) = m * n * (n - 1) * (n - 4) := by
  rw [two_mul_stableDim_k1_onesL _ rfl _ rfl, l4ModTriple6_neg,
    two_mul_standardCount_twoColTwoDiagram, show n - 5 + 4 = n - 1 by omega,
    show n - 5 + 1 = n - 4 by omega]; ring
/-- `d_{m, n}(γ₆) = m * n * (n - 1) * (n - 4) / 2` (`L1484`). -/
theorem stableDim_l4ModTriple6 (m n : ℕ) (hm : 1 ≤ m) (hn : 5 ≤ n) :
    stableDim (l4ModTriple6 m n hm hn) = m * n * (n - 1) * (n - 4) / 2 := by
  have h := two_mul_stableDim_l4ModTriple6 m n hm hn; omega

/-- `2 * d_{m, n}(γ₇) = m * n * (m - 1) * (n - 1) * (n - 3)` (`L1485`). -/
theorem two_mul_stableDim_l4ModTriple7 (m n : ℕ) (hm : 2 ≤ m) (hn : 4 ≤ n) :
    2 * stableDim (l4ModTriple7 m n hm hn) = m * n * (m - 1) * (n - 1) * (n - 3) := by
  rw [two_mul_stableDim_k2 _ rfl, l4ModTriple7_pos, l4ModTriple7_neg,
    standardCount_ofPartition_ones, standardCount_hookTwoDiagram,
    show n - 4 + 1 = n - 3 by omega]; ring
/-- `d_{m, n}(γ₇) = m * n * (m - 1) * (n - 1) * (n - 3) / 2` (`L1485`). -/
theorem stableDim_l4ModTriple7 (m n : ℕ) (hm : 2 ≤ m) (hn : 4 ≤ n) :
    stableDim (l4ModTriple7 m n hm hn) = m * n * (m - 1) * (n - 1) * (n - 3) / 2 := by
  have h := two_mul_stableDim_l4ModTriple7 m n hm hn; omega

/-- `2 * d_{m, n}(γ₈) = m * n * (m - 1) * (n - 1)` (`L1486`). -/
theorem two_mul_stableDim_l4ModTriple8 (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    2 * stableDim (l4ModTriple8 m n hm hn) = m * n * (m - 1) * (n - 1) := by
  rw [two_mul_stableDim_k2 _ rfl, l4ModTriple8_pos, l4ModTriple8_neg,
    standardCount_ofPartition_ones, standardCount_ofPartition_ones]; ring
/-- `d_{m, n}(γ₈) = m * n * (m - 1) * (n - 1) / 2` (`L1486`). -/
theorem stableDim_l4ModTriple8 (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    stableDim (l4ModTriple8 m n hm hn) = m * n * (m - 1) * (n - 1) / 2 := by
  have h := two_mul_stableDim_l4ModTriple8 m n hm hn; omega

/-- `6 * d_{m, n}(γ₉) = m * n * (m - 1) * (n - 1) * (m - 2) * (n - 2)` (`L1487`). -/
theorem six_mul_stableDim_l4ModTriple9 (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    6 * stableDim (l4ModTriple9 m n hm hn) =
      m * n * (m - 1) * (n - 1) * (m - 2) * (n - 2) := by
  rw [stableDim_eq_choose_mul_standardCount, l4ModTriple9_k, l4ModTriple9_pos, l4ModTriple9_neg,
    standardCount_ofPartition_ones, standardCount_ofPartition_ones, show (3 : ℕ)! = 6 from rfl,
    mul_one, mul_one, show 6 * (m.choose 3 * n.choose 3 * 6) =
      (6 * m.choose 3) * (6 * n.choose 3) by ring,
    six_mul_choose_three, six_mul_choose_three]; ring
/-- `d_{m, n}(γ₉) = m * n * (m - 1) * (n - 1) * (m - 2) * (n - 2) / 6` (`L1487`). -/
theorem stableDim_l4ModTriple9 (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    stableDim (l4ModTriple9 m n hm hn) =
      m * n * (m - 1) * (n - 1) * (m - 2) * (n - 2) / 6 := by
  have h := six_mul_stableDim_l4ModTriple9 m n hm hn; omega

end L4Triples

/-! ### 2. Shared `l = 4` Level-by-Level Recursion (`2 ≤ m`, `5 ≤ n`, `N = m + n - 4`) -/

section L4Recursion

private def l4Depth2Adm (m n : ℕ) (hm : 1 ≤ m) (hn : 3 ≤ n) : BrauerTriple m (n - 2) :=
  ⟨1, le_min hm (by omega), YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 1)),
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 3)),
    by rw [YoungDiagram.card_ofPartition], by rw [YoungDiagram.card_ofPartition]; omega⟩
@[simp] private lemma ht_l4Depth2Adm (m n hm hn) : ht (l4Depth2Adm m n hm hn) = m + n - 4 := by
  dsimp only [l4Depth2Adm]; simp only [ht_def, colLen_zero_ofPartition_ones]; omega

private def l4Depth1Adm1 (m n : ℕ) (hm : 1 ≤ m) (hn : 4 ≤ n) : BrauerTriple m (n - 1) :=
  ⟨1, le_min hm (by omega), YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 1)),
    hookTwoDiagram (n - 4),
    by rw [YoungDiagram.card_ofPartition], by rw [card_hookTwoDiagram]; omega⟩
@[simp] private lemma ht_l4Depth1Adm1 (m n hm hn) : ht (l4Depth1Adm1 m n hm hn) = m + n - 4 := by
  dsimp only [l4Depth1Adm1]
  rw [ht_def, colLen_zero_ofPartition_ones, colLen_zero_hookTwoDiagram]; omega

private def l4Depth1Adm2 (m n : ℕ) (hm : 2 ≤ m) (hn : 3 ≤ n) : BrauerTriple m (n - 1) :=
  ⟨2, le_min hm (by omega), YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 2)),
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 3)),
    by rw [YoungDiagram.card_ofPartition], by rw [YoungDiagram.card_ofPartition]; omega⟩
@[simp] private lemma ht_l4Depth1Adm2 (m n hm hn) : ht (l4Depth1Adm2 m n hm hn) = m + n - 5 := by
  dsimp only [l4Depth1Adm2]; simp only [ht_def, colLen_zero_ofPartition_ones]; omega

private def l4Depth1Adm3 (m n : ℕ) (hm : 3 ≤ m) (hn : 2 ≤ n) : BrauerTriple m (n - 1) :=
  ⟨1, le_min (by omega) (by omega), hookTwoDiagram (m - 3),
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 2)),
    by rw [card_hookTwoDiagram]; omega, by rw [YoungDiagram.card_ofPartition]; omega⟩
@[simp] private lemma ht_l4Depth1Adm3 (m n hm hn) : ht (l4Depth1Adm3 m n hm hn) = m + n - 4 := by
  dsimp only [l4Depth1Adm3]
  rw [ht_def, colLen_zero_hookTwoDiagram, colLen_zero_ofPartition_ones]; omega

private lemma l4Depth1Adm1_ne_2 (m n : ℕ) (hm : 2 ≤ m) (hn : 4 ≤ n) :
    l4Depth1Adm1 m n (by omega) hn ≠ l4Depth1Adm2 m n hm (by omega) :=
  ne_of_tripleTag_ne (by
    rw [tripleTag_def, tripleTag_def]; dsimp only [l4Depth1Adm1, l4Depth1Adm2]; simp)
private lemma l4Depth1Adm1_ne_3 (m n : ℕ) (hm : 3 ≤ m) (hn : 4 ≤ n) :
    l4Depth1Adm1 m n (by omega) hn ≠ l4Depth1Adm3 m n hm (by omega) :=
  ne_of_tripleTag_ne (by
    rw [tripleTag_def, tripleTag_def]; dsimp only [l4Depth1Adm1, l4Depth1Adm3]
    rw [colLen_one_ofPartition_ones, colLen_one_ofPartition_ones]; simp)

private lemma stableDim_predAddFirstCol_cast_one {m n : ℕ} (γ : BrauerTriple m n)
    (hr : n = (n - 1) + 1) (hk : γ.k = 1) :
    stableDim (predAddFirstCol (γ.cast rfl hr) (by simp [hk])) =
      standardCount (addFirstColBox γ.pos) * standardCount γ.neg := by
  rw [stableDim_eq_choose_mul_standardCount, predAddFirstCol_k, predAddFirstCol_pos,
    predAddFirstCol_neg, BrauerTriple.cast_k, BrauerTriple.cast_pos, BrauerTriple.cast_neg, hk]
  simp

private lemma stableDim_predAddFirstCol_cast_two {m n : ℕ} (γ : BrauerTriple m n)
    (hr : n = (n - 1) + 1) (hk : γ.k = 2) :
    stableDim (predAddFirstCol (γ.cast rfl hr) (by simp [hk])) =
      m * (n - 1) * standardCount (addFirstColBox γ.pos) * standardCount γ.neg := by
  rw [stableDim_eq_choose_mul_standardCount, predAddFirstCol_k, predAddFirstCol_pos,
    predAddFirstCol_neg, BrauerTriple.cast_k, BrauerTriple.cast_pos, BrauerTriple.cast_neg, hk]
  simp

private lemma inadmDim_l4_depth3 {m n : ℕ} (_hm : 2 ≤ m) (hn : 5 ≤ n)
    {x : BrauerTriple m (n - 3)} (hx : IsAdmissible (m + n - 4) x) :
    inadmDim (m + n - 4) m (n - 3) x = 0 := by
  have hr : n - 3 = (n - 4) + 1 := by omega
  let x' := x.cast rfl hr
  rw [← inadmDim_cast hr x, inadmDim_succ_eq _ _ _ (by simpa [x'] using hx)]
  rw [Finset.sum_eq_zero fun y _ ↦ by
    split_ifs <;> simp [inadmDim_eq_zero_of_le (m + n - 4) m (n - 4) (by omega) y]]
  rw [zero_add, dite_eq_right (by
    rintro ⟨hk, hht⟩; have := ht_add_delFirstCol_cards x
    simp only [BrauerTriple.cast_k, ht_cast] at hk hht; omega)]

private lemma inadmDim_l4_depth2 {m n : ℕ} (hm : 2 ≤ m) (hn : 5 ≤ n)
    {x : BrauerTriple m (n - 2)} (hx : IsAdmissible (m + n - 4) x) :
    inadmDim (m + n - 4) m (n - 2) x =
      if x = l4Depth2Adm m n (by omega) (by omega) then 1 else 0 := by
  have hr : n - 2 = (n - 3) + 1 := by omega
  let x' := x.cast rfl hr
  rw [← inadmDim_cast hr x, inadmDim_succ_eq _ _ _ (by simpa [x'] using hx)]
  rw [Finset.sum_eq_zero fun y _ ↦ by
    by_cases h : IsAdmissible (m + n - 4) y ∧ BrauerStep m y x'
    · rw [ite_eq_left h, inadmDim_l4_depth3 hm hn h.1]
    · rw [ite_eq_right h], zero_add]
  by_cases hx_eq : x = l4Depth2Adm m n (by omega) (by omega)
  · rw [hx_eq, ite_eq_left rfl, dite_eq_left ⟨by rw [BrauerTriple.cast_k]; exact Nat.zero_lt_one,
      by simp [ht_cast, ht_l4Depth2Adm]⟩, stableDim_predAddFirstCol_cast_one _ hr rfl]
    dsimp only [l4Depth2Adm]
    rw [addFirstColBox_ofPartition_ones, standardCount_ofPartition_ones,
      standardCount_ofPartition_ones, mul_one]
  · rw [ite_eq_right hx_eq]; refine dite_eq_right fun ⟨hk, hht⟩ ↦ hx_eq ?_
    have hcards := ht_add_delFirstCol_cards x'
    simp only [x', BrauerTriple.cast_k, BrauerTriple.cast_pos, BrauerTriple.cast_neg,
      ht_cast] at hk hht hcards
    have hk1 : x.k = 1 := by omega
    ext1; exacts [hk1,
      eq_ofPartition_ones_of_card_delFirstCol_eq_zero (by rw [x.card_pos, hk1]) (by omega),
      eq_ofPartition_ones_of_card_delFirstCol_eq_zero (by rw [x.card_neg, hk1]; omega) (by omega)]

private lemma brauerStep_l4Depth2Adm_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 5 ≤ n)
    {y : BrauerTriple m (n - 1)} (hy : IsAdmissible (m + n - 4) y) :
    BrauerStep m (l4Depth2Adm m n (by omega) (by omega))
        (y.cast rfl (by omega : n - 1 = (n - 2) + 1)) ↔
      y = l4Depth1Adm1 m n (by omega) (by omega) ∨ y = l4Depth1Adm2 m n hm (by omega) := by
  rw [brauerStep_iff]; simp only [BrauerTriple.cast_k, BrauerTriple.cast_pos, BrauerTriple.cast_neg]
  refine ⟨?_, ?_⟩
  · rintro (⟨hk, hpos, hle, _⟩ | ⟨hk, hneg, hle, _⟩)
    · left; dsimp only [l4Depth2Adm] at hk hpos hle
      have := YoungDiagram.colLen_le_of_le hle 0; rw [colLen_zero_ofPartition_ones] at this
      rw [isAdmissible_def, ht_def, hpos, colLen_zero_ofPartition_ones] at hy
      have := card_delFirstCol_add_colLen y.neg; have hcard_y := y.card_neg
      obtain ⟨_, hneg_eq⟩ := eq_hookTwoDiagram_of_card_delFirstCol_eq_one
        (by omega : (delFirstCol y.neg).card = 1)
      rw [hcard_y, hk] at hneg_eq
      ext1 <;> simp [l4Depth1Adm1, hk, hpos, hneg_eq, show n - 1 - 1 - 2 = n - 4 by omega]
    · right; dsimp only [l4Depth2Adm] at hk hneg hle
      have hpos_eq := le_ofPartition_ones_of_card hle; rw [y.card_pos, hk] at hpos_eq
      ext1 <;> simp [l4Depth1Adm2, hk, hpos_eq, hneg]
  · rintro (rfl | rfl)
    · dsimp only [l4Depth2Adm, l4Depth1Adm1]
      exact Or.inl ⟨rfl, rfl, (ofPartition_ones_le_hookTwoDiagram_iff _ _).mpr (by omega),
        by simp; omega⟩
    · dsimp only [l4Depth2Adm, l4Depth1Adm2]
      exact Or.inr ⟨rfl, rfl, (ofPartition_ones_le_iff _ _).mpr (by omega), by simp; omega⟩

private lemma l4Depth1PredCond_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 5 ≤ n)
    (y : BrauerTriple m (n - 1)) :
    (0 < y.k ∧ ht y = m + n - 4) ↔
      y = l4Depth1Adm1 m n (by omega) (by omega) ∨
        (∃ hm3 : 3 ≤ m, y = l4Depth1Adm3 m n hm3 (by omega)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hk, hht⟩; have hcards := ht_add_delFirstCol_cards y; have hk1 : y.k = 1 := by omega
    rcases (by omega : ((delFirstCol y.pos).card = 1 ∧ (delFirstCol y.neg).card = 0) ∨
        ((delFirstCol y.pos).card = 0 ∧ (delFirstCol y.neg).card = 1)) with
        ⟨hp1, hn0⟩ | ⟨hp0, hn1⟩
    · obtain ⟨hp2, hpos_eq⟩ := eq_hookTwoDiagram_of_card_delFirstCol_eq_one hp1
      have hm3 : 3 ≤ m := by rw [y.card_pos, hk1] at hp2; omega
      rw [y.card_pos, hk1, show m - 1 - 2 = m - 3 by omega] at hpos_eq
      exact Or.inr ⟨hm3, by ext1; exacts [hk1, hpos_eq,
        eq_ofPartition_ones_of_card_delFirstCol_eq_zero (by rw [y.card_neg, hk1]; omega) hn0]⟩
    · obtain ⟨_, hneg_eq⟩ := eq_hookTwoDiagram_of_card_delFirstCol_eq_one hn1
      rw [y.card_neg, hk1, show n - 1 - 1 - 2 = n - 4 by omega] at hneg_eq
      exact Or.inl (by ext1; exacts [hk1,
        eq_ofPartition_ones_of_card_delFirstCol_eq_zero (by rw [y.card_pos, hk1]) hp0, hneg_eq])
  · rintro (rfl | ⟨hm3, rfl⟩) <;> exact ⟨Nat.zero_lt_one, by simp⟩

private lemma l4Depth1_pred_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 5 ≤ n)
    (y : BrauerTriple m (n - 1)) (hr : n - 1 = (n - 2) + 1) :
    (if h : 0 < (y.cast rfl hr).k ∧ ht (y.cast rfl hr) = m + n - 4 then
        stableDim (predAddFirstCol (y.cast rfl hr) h.1) else 0) =
      (if y = l4Depth1Adm1 m n (by omega) (by omega) then n - 3 else 0) +
      (if hm3 : 3 ≤ m then
        if y = l4Depth1Adm3 m n hm3 (by omega) then m - 1 else 0 else 0) := by
  by_cases hcond : 0 < y.k ∧ ht y = m + n - 4
  · rw [dite_eq_left (by simpa [BrauerTriple.cast_k, ht_cast] using hcond)]
    rcases (l4Depth1PredCond_iff hm hn y).mp hcond with rfl | ⟨hm3, rfl⟩
    · rw [stableDim_predAddFirstCol_cast_one _ hr rfl]; conv_lhs => dsimp only [l4Depth1Adm1]
      rw [addFirstColBox_ofPartition_ones, standardCount_ofPartition_ones,
        standardCount_hookTwoDiagram, one_mul, show n - 4 + 1 = n - 3 by omega, ite_eq_left rfl]
      by_cases hm3 : 3 ≤ m
      · rw [dite_eq_left hm3, ite_eq_right (l4Depth1Adm1_ne_3 m n hm3 (by omega)), add_zero]
      · rw [dite_eq_right hm3, add_zero]
    · rw [stableDim_predAddFirstCol_cast_one _ hr rfl]; conv_lhs => dsimp only [l4Depth1Adm3]
      rw [addFirstColBox_hookTwoDiagram, show m - 3 + 1 = m - 2 by omega,
        standardCount_hookTwoDiagram, standardCount_ofPartition_ones, mul_one,
        show m - 2 + 1 = m - 1 by omega,
        ite_eq_right (l4Depth1Adm1_ne_3 m n hm3 (by omega)).symm, dite_eq_left hm3,
        ite_eq_left rfl, zero_add]
  · rw [dite_eq_right (by simpa [BrauerTriple.cast_k, ht_cast] using hcond),
      ite_eq_right fun h ↦ hcond ((l4Depth1PredCond_iff hm hn y).mpr (Or.inl h))]
    by_cases hm3 : 3 ≤ m
    · rw [dite_eq_left hm3,
        ite_eq_right fun h ↦ hcond ((l4Depth1PredCond_iff hm hn y).mpr (Or.inr ⟨hm3, h⟩))]
    · rw [dite_eq_right hm3]

private lemma inadmDim_l4_depth1 {m n : ℕ} (hm : 2 ≤ m) (hn : 5 ≤ n)
    {y : BrauerTriple m (n - 1)} (hy : IsAdmissible (m + n - 4) y) :
    inadmDim (m + n - 4) m (n - 1) y =
      (if y = l4Depth1Adm1 m n (by omega) (by omega) then n - 2 else 0) +
      (if y = l4Depth1Adm2 m n hm (by omega) then 1 else 0) +
      (if hm3 : 3 ≤ m then
        if y = l4Depth1Adm3 m n hm3 (by omega) then m - 1 else 0 else 0) := by
  have hr : n - 1 = (n - 2) + 1 := by omega
  let y' := y.cast rfl hr; let d2 := l4Depth2Adm m n (by omega) (by omega)
  have hd2 : IsAdmissible (m + n - 4) d2 := by rw [isAdmissible_def, ht_l4Depth2Adm]
  rw [← inadmDim_cast hr y, inadmDim_succ_eq _ _ _ (by simpa [y'] using hy),
    Finset.sum_congr rfl (g := fun x ↦
      if IsAdmissible (m + n - 4) x ∧ BrauerStep m x y' then
        (if x = d2 then 1 else 0) else 0)
      (fun x _ ↦ by
        by_cases h : IsAdmissible (m + n - 4) x ∧ BrauerStep m x y'
        · rw [ite_eq_left h, ite_eq_left h]; dsimp only [d2]; rw [inadmDim_l4_depth2 hm hn h.1]
        · rw [ite_eq_right h, ite_eq_right h]),
    sum_adm_ite_eq hd2]
  simp only [d2, y', brauerStep_l4Depth2Adm_iff hm hn hy]
  rw [l4Depth1_pred_eq hm hn y hr]
  by_cases h1 : y = l4Depth1Adm1 m n (by omega) (by omega)
  · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_left h1,
      ite_eq_right (h1 ▸ l4Depth1Adm1_ne_2 m n hm (by omega)), add_zero]; omega
  · simp [h1]

private lemma inadmDim_l4_depth0_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 5 ≤ n)
    {γ : BrauerTriple m n} (hγ : IsAdmissible (m + n - 4) γ) :
    inadmDim (m + n - 4) m n γ =
      (if BrauerStep m (l4Depth1Adm1 m n (by omega) (by omega))
          (γ.cast rfl (by omega : n = (n - 1) + 1)) then n - 2 else 0) +
      (if BrauerStep m (l4Depth1Adm2 m n hm (by omega))
          (γ.cast rfl (by omega : n = (n - 1) + 1)) then 1 else 0) +
      (if hm3 : 3 ≤ m then
        if BrauerStep m (l4Depth1Adm3 m n hm3 (by omega))
            (γ.cast rfl (by omega : n = (n - 1) + 1)) then m - 1 else 0 else 0) +
      (if h : 0 < γ.k ∧ ht γ = m + n - 4 then
        stableDim (predAddFirstCol (γ.cast rfl (by omega : n = (n - 1) + 1))
          (by simp only [BrauerTriple.cast_k]; exact h.1)) else 0) := by
  have hn1 : n = (n - 1) + 1 := by omega
  let γ' := γ.cast rfl hn1
  let a1 := l4Depth1Adm1 m n (by omega) (by omega); let a2 := l4Depth1Adm2 m n hm (by omega)
  have ha1 : IsAdmissible (m + n - 4) a1 := by rw [isAdmissible_def, ht_l4Depth1Adm1]
  have ha2 : IsAdmissible (m + n - 4) a2 := by rw [isAdmissible_def, ht_l4Depth1Adm2]; omega
  rw [← inadmDim_cast hn1 γ, inadmDim_succ_eq _ _ _ (by simpa [γ'] using hγ),
    Finset.sum_congr rfl (g := fun a ↦
      if IsAdmissible (m + n - 4) a ∧ BrauerStep m a γ' then
        ((if a = a1 then n - 2 else 0) + (if a = a2 then 1 else 0) +
          (if hm3 : 3 ≤ m then
            if a = l4Depth1Adm3 m n hm3 (by omega) then m - 1 else 0 else 0)) else 0)
      (fun a _ ↦ by
        by_cases h : IsAdmissible (m + n - 4) a ∧ BrauerStep m a γ'
        · rw [ite_eq_left h, ite_eq_left h]; dsimp only [a1, a2]; rw [inadmDim_l4_depth1 hm hn h.1]
        · rw [ite_eq_right h, ite_eq_right h]),
    sum_adm_ite_add, sum_adm_ite_add, sum_adm_ite_eq ha1, sum_adm_ite_eq ha2]
  have hsum3 : (∑ a : BrauerTriple m (n - 1),
      if IsAdmissible (m + n - 4) a ∧ BrauerStep m a γ' then
        (if hm3 : 3 ≤ m then
          if a = l4Depth1Adm3 m n hm3 (by omega) then m - 1 else 0 else 0) else 0) =
      if hm3 : 3 ≤ m then
        if BrauerStep m (l4Depth1Adm3 m n hm3 (by omega)) γ' then m - 1 else 0 else 0 := by
    by_cases hm3 : 3 ≤ m
    · simp only [dite_eq_left hm3]
      exact sum_adm_ite_eq (by rw [isAdmissible_def, ht_l4Depth1Adm3]) γ' (m - 1)
    · simp [hm3]
  rw [hsum3]; dsimp only [a1, a2, γ']; congr 1
  by_cases hcond : 0 < γ.k ∧ ht γ = m + n - 4
  · rw [dite_eq_left hcond, dite_eq_left (by simpa [BrauerTriple.cast_k, ht_cast] using hcond)]
  · rw [dite_eq_right hcond, dite_eq_right (by simpa [BrauerTriple.cast_k, ht_cast] using hcond)]

private lemma brauerStep_l4Depth1Adm1_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 5 ≤ n)
    {γ : BrauerTriple m n} (hγ : IsAdmissible (m + n - 4) γ) :
    BrauerStep m (l4Depth1Adm1 m n (by omega) (by omega))
        (γ.cast rfl (by omega : n = (n - 1) + 1)) ↔
      γ = l4ModTriple5 m n (by omega) (by omega) ∨
        γ = l4ModTriple6 m n (by omega) hn ∨ γ = l4ModTriple7 m n hm (by omega) := by
  rw [brauerStep_iff]; simp only [BrauerTriple.cast_k, BrauerTriple.cast_pos, BrauerTriple.cast_neg]
  refine ⟨?_, ?_⟩
  · rintro (⟨hk, hpos, hle, _⟩ | ⟨hk, hneg, hle, _⟩)
    · dsimp only [l4Depth1Adm1] at hk hpos hle
      have := YoungDiagram.colLen_le_of_le hle 0; rw [colLen_zero_hookTwoDiagram] at this
      rw [isAdmissible_def, ht_def, hpos, colLen_zero_ofPartition_ones] at hγ
      have := card_delFirstCol_add_colLen γ.neg; have hcard := γ.card_neg
      rcases eq_hookThree_or_twoColTwo_of_card_delFirstCol_eq_two
          (by omega : (delFirstCol γ.neg).card = 2) with ⟨_, hneg_eq⟩ | ⟨_, hneg_eq⟩
      · left; rw [hcard, hk] at hneg_eq
        ext1 <;> simp [hk, hpos, hneg_eq, show n - 1 - 3 = n - 4 by omega]
      · right; left; rw [hcard, hk] at hneg_eq
        ext1 <;> simp [hk, hpos, hneg_eq, show n - 1 - 4 = n - 5 by omega]
    · right; right; dsimp only [l4Depth1Adm1] at hk hneg hle
      have hpos_eq := le_ofPartition_ones_of_card hle; rw [γ.card_pos, hk] at hpos_eq
      ext1 <;> simp [hk, hpos_eq, hneg]
  · dsimp only [l4Depth1Adm1]; rintro (rfl | rfl | rfl)
    · exact Or.inl ⟨rfl, rfl, by
        rw [l4ModTriple5_neg]; exact (hookTwoDiagram_le_hookThreeDiagram_iff _ _).mpr le_rfl,
        by simp⟩
    · exact Or.inl ⟨rfl, rfl, by
        rw [l4ModTriple6_neg]; exact (hookTwoDiagram_le_twoColTwoDiagram_iff _ _).mpr (by omega),
        by simp; omega⟩
    · exact Or.inr ⟨rfl, rfl, (ofPartition_ones_le_iff _ _).mpr (by omega), by simp; omega⟩

private lemma brauerStep_l4Depth1Adm2_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 5 ≤ n)
    {γ : BrauerTriple m n} (hγ : IsAdmissible (m + n - 4) γ) :
    BrauerStep m (l4Depth1Adm2 m n hm (by omega))
        (γ.cast rfl (by omega : n = (n - 1) + 1)) ↔
      γ = l4ModTriple7 m n hm (by omega) ∨ γ = l4ModTriple8 m n hm (by omega) ∨
        (∃ hm3 : 3 ≤ m, γ = l4ModTriple9 m n hm3 (by omega)) := by
  rw [brauerStep_iff]; simp only [BrauerTriple.cast_k, BrauerTriple.cast_pos, BrauerTriple.cast_neg]
  refine ⟨?_, ?_⟩
  · rintro (⟨hk, hpos, hle, _⟩ | ⟨hk, hneg, hle, hcard⟩)
    · dsimp only [l4Depth1Adm2] at hk hpos hle
      have := YoungDiagram.colLen_le_of_le hle 0; rw [colLen_zero_ofPartition_ones] at this
      rw [isAdmissible_def, ht_def, hpos, colLen_zero_ofPartition_ones] at hγ
      have := card_delFirstCol_add_colLen γ.neg; have hcard := γ.card_neg
      rcases (by omega : (delFirstCol γ.neg).card = 0 ∨ (delFirstCol γ.neg).card = 1) with
          h0 | h1
      · right; left
        have hneg_eq := eq_ofPartition_ones_of_card_delFirstCol_eq_zero (by rw [hcard, hk]) h0
        ext1 <;> simp [hk, hpos, hneg_eq]
      · left; obtain ⟨_, hneg_eq⟩ := eq_hookTwoDiagram_of_card_delFirstCol_eq_one h1
        rw [hcard, hk] at hneg_eq
        ext1 <;> simp [hk, hpos, hneg_eq, show n - 2 - 2 = n - 4 by omega]
    · dsimp only [l4Depth1Adm2] at hk hneg hle hcard; rw [YoungDiagram.card_ofPartition] at hcard
      have hpos_eq := le_ofPartition_ones_of_card hle; rw [γ.card_pos, hk] at hpos_eq
      exact Or.inr (Or.inr ⟨by omega, by ext1 <;> simp [hk, hpos_eq, hneg]⟩)
  · dsimp only [l4Depth1Adm2]; rintro (rfl | rfl | ⟨hm3, rfl⟩)
    · exact Or.inl ⟨rfl, rfl, by
        rw [l4ModTriple7_neg]; exact (ofPartition_ones_le_hookTwoDiagram_iff _ _).mpr (by omega),
        by simp; omega⟩
    · exact Or.inl ⟨rfl, rfl, (ofPartition_ones_le_iff _ _).mpr (by omega), by simp; omega⟩
    · exact Or.inr ⟨rfl, rfl, (ofPartition_ones_le_iff _ _).mpr (by omega), by simp; omega⟩

private lemma brauerStep_l4Depth1Adm3_iff {m n : ℕ} (hm : 3 ≤ m) (hn : 5 ≤ n)
    {γ : BrauerTriple m n} (hγ : IsAdmissible (m + n - 4) γ) :
    BrauerStep m (l4Depth1Adm3 m n hm (by omega))
        (γ.cast rfl (by omega : n = (n - 1) + 1)) ↔
      γ = l4ModTriple3 m n hm (by omega) ∨ γ = l4ModTriple8 m n (by omega) (by omega) ∨
        (∃ hm4 : 4 ≤ m, γ = l4ModTriple4 m n hm4 (by omega)) := by
  rw [brauerStep_iff]; simp only [BrauerTriple.cast_k, BrauerTriple.cast_pos, BrauerTriple.cast_neg]
  refine ⟨?_, ?_⟩
  · rintro (⟨hk, hpos, hle, _⟩ | ⟨hk, hneg, hle, hcard⟩)
    · left; dsimp only [l4Depth1Adm3] at hk hpos hle
      have := YoungDiagram.colLen_le_of_le hle 0; rw [colLen_zero_ofPartition_ones] at this
      rw [isAdmissible_def, ht_def, hpos, colLen_zero_hookTwoDiagram] at hγ
      have := card_delFirstCol_add_colLen γ.neg; have hcard := γ.card_neg
      obtain ⟨_, hneg_eq⟩ := eq_hookTwoDiagram_of_card_delFirstCol_eq_one
        (by omega : (delFirstCol γ.neg).card = 1)
      rw [hcard, hk] at hneg_eq
      ext1 <;> simp [hk, hpos, hneg_eq, show n - 1 - 2 = n - 3 by omega]
    · dsimp only [l4Depth1Adm3] at hk hneg hle hcard; rw [card_hookTwoDiagram] at hcard
      rcases le_hookTwoDiagram_of_card hle (by omega) with hones | ⟨hr1, hhook⟩
      · right; left; rw [show m - 3 + 1 = m - 2 by omega] at hones
        ext1 <;> simp [hk, hones, hneg]
      · rw [show m - 3 - 1 = m - 4 by omega] at hhook
        exact Or.inr (Or.inr ⟨by omega, by ext1 <;> simp [hk, hhook, hneg]⟩)
  · dsimp only [l4Depth1Adm3]; rintro (rfl | rfl | ⟨hm4, rfl⟩)
    · exact Or.inl ⟨rfl, rfl, by
        rw [l4ModTriple3_neg]; exact (ofPartition_ones_le_hookTwoDiagram_iff _ _).mpr (by omega),
        by simp; omega⟩
    · exact Or.inr ⟨rfl, rfl, by
        rw [l4ModTriple8_pos]; exact (ofPartition_ones_le_hookTwoDiagram_iff _ _).mpr (by omega),
        by simp; omega⟩
    · exact Or.inr ⟨rfl, rfl, by
        rw [l4ModTriple4_pos]; exact (hookTwoDiagram_le_iff _ _).mpr (by omega), by simp; omega⟩

private lemma l4PredCond_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 5 ≤ n) (γ : BrauerTriple m n) :
    (0 < γ.k ∧ ht γ = m + n - 4) ↔
      (∃ hm4 : 4 ≤ m, γ = l4ModTriple1 m n hm4 (by omega)) ∨
      (∃ hm5 : 5 ≤ m, γ = l4ModTriple2 m n hm5 (by omega)) ∨
      (∃ hm3 : 3 ≤ m, γ = l4ModTriple3 m n hm3 (by omega)) ∨
      γ = l4ModTriple5 m n (by omega) (by omega) ∨
      γ = l4ModTriple6 m n (by omega) hn ∨ γ = l4ModTriple8 m n hm (by omega) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hk, hht⟩; have hcards := ht_add_delFirstCol_cards γ
    rcases (by omega :
        (γ.k = 2 ∧ (delFirstCol γ.pos).card = 0 ∧ (delFirstCol γ.neg).card = 0) ∨
        (γ.k = 1 ∧ (delFirstCol γ.pos).card = 2 ∧ (delFirstCol γ.neg).card = 0) ∨
        (γ.k = 1 ∧ (delFirstCol γ.pos).card = 1 ∧ (delFirstCol γ.neg).card = 1) ∨
        (γ.k = 1 ∧ (delFirstCol γ.pos).card = 0 ∧ (delFirstCol γ.neg).card = 2)) with
        ⟨hk2, hp0, hn0⟩ | ⟨hk1, hp2, hn0⟩ | ⟨hk1, hp1, hn1⟩ | ⟨hk1, hp0, hn2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext1; exacts [hk2,
        eq_ofPartition_ones_of_card_delFirstCol_eq_zero (by rw [γ.card_pos, hk2]) hp0,
        eq_ofPartition_ones_of_card_delFirstCol_eq_zero (by rw [γ.card_neg, hk2]) hn0])))))
    · have hn_eq := eq_ofPartition_ones_of_card_delFirstCol_eq_zero (by rw [γ.card_neg, hk1]) hn0
      rcases eq_hookThree_or_twoColTwo_of_card_delFirstCol_eq_two hp2 with ⟨hp3, hpe⟩ | ⟨hp4, hpe⟩
      · have hm4 : 4 ≤ m := by rw [γ.card_pos, hk1] at hp3; omega
        rw [γ.card_pos, hk1, show m - 1 - 3 = m - 4 by omega] at hpe
        exact Or.inl ⟨hm4, by ext1 <;> simp [hk1, hpe, hn_eq]⟩
      · have hm5 : 5 ≤ m := by rw [γ.card_pos, hk1] at hp4; omega
        rw [γ.card_pos, hk1, show m - 1 - 4 = m - 5 by omega] at hpe
        exact Or.inr (Or.inl ⟨hm5, by ext1 <;> simp [hk1, hpe, hn_eq]⟩)
    · obtain ⟨hp2, hpe⟩ := eq_hookTwoDiagram_of_card_delFirstCol_eq_one hp1
      obtain ⟨_, hne⟩ := eq_hookTwoDiagram_of_card_delFirstCol_eq_one hn1
      have hm3 : 3 ≤ m := by rw [γ.card_pos, hk1] at hp2; omega
      rw [γ.card_pos, hk1, show m - 1 - 2 = m - 3 by omega] at hpe
      rw [γ.card_neg, hk1, show n - 1 - 2 = n - 3 by omega] at hne
      exact Or.inr (Or.inr (Or.inl ⟨hm3, by ext1 <;> simp [hk1, hpe, hne]⟩))
    · have hp_eq := eq_ofPartition_ones_of_card_delFirstCol_eq_zero (by rw [γ.card_pos, hk1]) hp0
      rcases eq_hookThree_or_twoColTwo_of_card_delFirstCol_eq_two hn2 with ⟨_, hne⟩ | ⟨_, hne⟩
      · rw [γ.card_neg, hk1, show n - 1 - 3 = n - 4 by omega] at hne
        exact Or.inr (Or.inr (Or.inr (Or.inl (by ext1 <;> simp [hk1, hp_eq, hne]))))
      · rw [γ.card_neg, hk1, show n - 1 - 4 = n - 5 by omega] at hne
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext1 <;> simp [hk1, hp_eq, hne])))))
  · rintro (⟨hm4, rfl⟩ | ⟨hm5, rfl⟩ | ⟨hm3, rfl⟩ | rfl | rfl | rfl) <;> simp

private lemma isMod_iff_inadmDim_pos {m n N : ℕ} (γ : BrauerTriple m n) :
    IsMod m n N γ ↔ IsAdmissible N γ ∧ 0 < inadmDim N m n γ := by rw [isMod_def, inadmDim_end]

private lemma tag1 {m n} (hm : 4 ≤ m) (hn : 1 ≤ n) :
    tripleTag (l4ModTriple1 m n hm hn) = (1, 2, 1, 0, 0) := by
  rw [tripleTag_def]; dsimp only [l4ModTriple1]; rw [colLen_one_ofPartition_ones]; simp
private lemma tag2 {m n} (hm : 5 ≤ m) (hn : 1 ≤ n) :
    tripleTag (l4ModTriple2 m n hm hn) = (1, 2, 2, 0, 0) := by
  rw [tripleTag_def]; dsimp only [l4ModTriple2]; rw [colLen_one_ofPartition_ones]; simp
private lemma tag3 {m n} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    tripleTag (l4ModTriple3 m n hm hn) = (1, 1, 1, 1, 1) := by rw [tripleTag_def]; simp
private lemma tag4 {m n} (hm : 4 ≤ m) (hn : 2 ≤ n) :
    tripleTag (l4ModTriple4 m n hm hn) = (2, 1, 1, 0, 0) := by
  rw [tripleTag_def]; dsimp only [l4ModTriple4]; rw [colLen_one_ofPartition_ones]; simp
private lemma tag5 {m n} (hm : 1 ≤ m) (hn : 4 ≤ n) :
    tripleTag (l4ModTriple5 m n hm hn) = (1, 0, 0, 2, 1) := by
  rw [tripleTag_def]; dsimp only [l4ModTriple5]; rw [colLen_one_ofPartition_ones]; simp
private lemma tag6 {m n} (hm : 1 ≤ m) (hn : 5 ≤ n) :
    tripleTag (l4ModTriple6 m n hm hn) = (1, 0, 0, 2, 2) := by
  rw [tripleTag_def]; dsimp only [l4ModTriple6]; rw [colLen_one_ofPartition_ones]; simp
private lemma tag7 {m n} (hm : 2 ≤ m) (hn : 4 ≤ n) :
    tripleTag (l4ModTriple7 m n hm hn) = (2, 0, 0, 1, 1) := by
  rw [tripleTag_def]; dsimp only [l4ModTriple7]; rw [colLen_one_ofPartition_ones]; simp
private lemma tag8 {m n} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    tripleTag (l4ModTriple8 m n hm hn) = (2, 0, 0, 0, 0) := by
  rw [tripleTag_def]; dsimp only [l4ModTriple8]
  rw [colLen_one_ofPartition_ones, colLen_one_ofPartition_ones]; simp
private lemma tag9 {m n} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    tripleTag (l4ModTriple9 m n hm hn) = (3, 0, 0, 0, 0) := by
  rw [tripleTag_def]; dsimp only [l4ModTriple9]
  rw [colLen_one_ofPartition_ones, colLen_one_ofPartition_ones]; simp

private lemma not_step1 {m n : ℕ} (hm : 2 ≤ m) (hn : 5 ≤ n) {γ : BrauerTriple m n}
    (hγ : IsAdmissible (m + n - 4) γ) {t} (htag : tripleTag γ = t)
    (hne : t ∉ [(1, 0, 0, 2, 1), (1, 0, 0, 2, 2), (2, 0, 0, 1, 1)] := by decide) :
    ¬ BrauerStep m (l4Depth1Adm1 m n (by omega) (by omega))
        (γ.cast rfl (by omega : n = (n - 1) + 1)) := by
  rw [brauerStep_l4Depth1Adm1_iff hm hn hγ]
  rintro (rfl | rfl | rfl) <;> simp only [tag5, tag6, tag7] at htag <;> exact hne (by simp [← htag])

private lemma not_step2 {m n : ℕ} (hm : 2 ≤ m) (hn : 5 ≤ n) {γ : BrauerTriple m n}
    (hγ : IsAdmissible (m + n - 4) γ) {t} (htag : tripleTag γ = t)
    (hne : t ∉ [(2, 0, 0, 1, 1), (2, 0, 0, 0, 0), (3, 0, 0, 0, 0)] := by decide) :
    ¬ BrauerStep m (l4Depth1Adm2 m n hm (by omega))
        (γ.cast rfl (by omega : n = (n - 1) + 1)) := by
  rw [brauerStep_l4Depth1Adm2_iff hm hn hγ]
  rintro (rfl | rfl | ⟨_, rfl⟩) <;>
    simp only [tag7, tag8, tag9] at htag <;> exact hne (by simp [← htag])

private lemma ite_step3_zero {m n : ℕ} (hn : 5 ≤ n) {γ : BrauerTriple m n}
    (hγ : IsAdmissible (m + n - 4) γ) {t} (htag : tripleTag γ = t)
    (hne : t ∉ [(1, 1, 1, 1, 1), (2, 0, 0, 0, 0), (2, 1, 1, 0, 0)] := by decide) :
    (if hm3 : 3 ≤ m then if BrauerStep m (l4Depth1Adm3 m n hm3 (by omega))
      (γ.cast rfl (by omega : n = (n - 1) + 1)) then m - 1 else 0 else 0) = 0 := by
  by_cases hm3 : 3 ≤ m
  · rw [dite_eq_left hm3]; refine ite_eq_right fun h ↦ ?_
    rw [brauerStep_l4Depth1Adm3_iff hm3 hn hγ] at h
    rcases h with rfl | rfl | ⟨_, rfl⟩ <;>
      simp only [tag3, tag8, tag4] at htag <;> exact hne (by simp [← htag])
  · exact dite_eq_right hm3

private lemma deltaMod_l4_pred_only {m n : ℕ} (hm : 2 ≤ m) (hn : 5 ≤ n)
    {γ : BrauerTriple m n} (ha : IsAdmissible (m + n - 4) γ) {t} (htag : tripleTag γ = t)
    (hk : γ.k = 1) (hht : ht γ = m + n - 4)
    (h1 : t ∉ [(1, 0, 0, 2, 1), (1, 0, 0, 2, 2), (2, 0, 0, 1, 1)] := by decide)
    (h2 : t ∉ [(2, 0, 0, 1, 1), (2, 0, 0, 0, 0), (3, 0, 0, 0, 0)] := by decide)
    (h3 : t ∉ [(1, 1, 1, 1, 1), (2, 0, 0, 0, 0), (2, 1, 1, 0, 0)] := by decide) :
    deltaMod m n (m + n - 4) γ = standardCount (addFirstColBox γ.pos) * standardCount γ.neg := by
  rw [← inadmDim_end, inadmDim_l4_depth0_eq hm hn ha, ite_eq_right (not_step1 hm hn ha htag h1),
    ite_eq_right (not_step2 hm hn ha htag h2), ite_step3_zero hn ha htag h3,
    dite_eq_left ⟨by omega, hht⟩, zero_add, zero_add, zero_add,
    stableDim_predAddFirstCol_cast_one _ _ hk]

private lemma deltaMod_l4_step1_pred {m n : ℕ} (hm : 2 ≤ m) (hn : 5 ≤ n)
    {γ : BrauerTriple m n} (ha : IsAdmissible (m + n - 4) γ) {t} (htag : tripleTag γ = t)
    (h1 : BrauerStep m (l4Depth1Adm1 m n (by omega) (by omega))
      (γ.cast rfl (by omega : n = (n - 1) + 1))) (hk : γ.k = 1) (hht : ht γ = m + n - 4)
    (h2 : t ∉ [(2, 0, 0, 1, 1), (2, 0, 0, 0, 0), (3, 0, 0, 0, 0)] := by decide)
    (h3 : t ∉ [(1, 1, 1, 1, 1), (2, 0, 0, 0, 0), (2, 1, 1, 0, 0)] := by decide) :
    deltaMod m n (m + n - 4) γ =
      (n - 2) + standardCount (addFirstColBox γ.pos) * standardCount γ.neg := by
  rw [← inadmDim_end, inadmDim_l4_depth0_eq hm hn ha, ite_eq_left h1,
    ite_eq_right (not_step2 hm hn ha htag h2), ite_step3_zero hn ha htag h3,
    dite_eq_left ⟨by omega, hht⟩, add_zero, add_zero, stableDim_predAddFirstCol_cast_one _ _ hk]

/-- `2 * δ_{m, n, m + n - 4}(γ₁) = (m - 1) * (m - 2)` (`L1496`). -/
theorem two_mul_deltaMod_l4ModTriple1 (m n : ℕ) (hm : 4 ≤ m) (hn : 5 ≤ n) :
    2 * deltaMod m n (m + n - 4) (l4ModTriple1 m n hm (by omega)) = (m - 1) * (m - 2) := by
  rw [deltaMod_l4_pred_only (by omega) hn (by rw [isAdmissible_def, ht_l4ModTriple1])
    (tag1 hm (by omega : 1 ≤ n)) rfl (ht_l4ModTriple1 _ _ _ _)]
  simp only [l4ModTriple1_pos, l4ModTriple1_neg, addFirstColBox_hookThreeDiagram,
    standardCount_ofPartition_ones, mul_one]
  rw [two_mul_standardCount_hookThreeDiagram, show m - 4 + 1 + 2 = m - 1 by omega,
    show m - 4 + 1 + 1 = m - 2 by omega]
/-- `δ_{m, n, m + n - 4}(γ₁) = (m - 1) * (m - 2) / 2` (`L1496`). -/
theorem deltaMod_l4ModTriple1 (m n : ℕ) (hm : 4 ≤ m) (hn : 5 ≤ n) :
    deltaMod m n (m + n - 4) (l4ModTriple1 m n hm (by omega)) = (m - 1) * (m - 2) / 2 := by
  have h := two_mul_deltaMod_l4ModTriple1 m n hm hn; omega

/-- `2 * δ_{m, n, m + n - 4}(γ₂) = m * (m - 3)` (`L1497`). -/
theorem two_mul_deltaMod_l4ModTriple2 (m n : ℕ) (hm : 5 ≤ m) (hn : 5 ≤ n) :
    2 * deltaMod m n (m + n - 4) (l4ModTriple2 m n hm (by omega)) = m * (m - 3) := by
  rw [deltaMod_l4_pred_only (by omega) hn (by rw [isAdmissible_def, ht_l4ModTriple2])
    (tag2 hm (by omega : 1 ≤ n)) rfl (ht_l4ModTriple2 _ _ _ _)]
  simp only [l4ModTriple2_pos, l4ModTriple2_neg, addFirstColBox_twoColTwoDiagram,
    standardCount_ofPartition_ones, mul_one]
  rw [two_mul_standardCount_twoColTwoDiagram, show m - 5 + 1 + 4 = m by omega,
    show m - 5 + 1 + 1 = m - 3 by omega]
/-- `δ_{m, n, m + n - 4}(γ₂) = m * (m - 3) / 2` (`L1497`). -/
theorem deltaMod_l4ModTriple2 (m n : ℕ) (hm : 5 ≤ m) (hn : 5 ≤ n) :
    deltaMod m n (m + n - 4) (l4ModTriple2 m n hm (by omega)) = m * (m - 3) / 2 := by
  have h := two_mul_deltaMod_l4ModTriple2 m n hm hn; omega

/-- `δ_{m, n, m + n - 4}(γ₃) = (m - 1) * (n - 1)` (`L1499`). -/
theorem deltaMod_l4ModTriple3 (m n : ℕ) (hm : 3 ≤ m) (hn : 5 ≤ n) :
    deltaMod m n (m + n - 4) (l4ModTriple3 m n hm (by omega)) = (m - 1) * (n - 1) := by
  let g := l4ModTriple3 m n hm (by omega)
  have ha : IsAdmissible (m + n - 4) g := by rw [isAdmissible_def, ht_l4ModTriple3]
  have htag := tag3 hm (by omega : 3 ≤ n)
  rw [← inadmDim_end, inadmDim_l4_depth0_eq (by omega) hn ha,
    ite_eq_right (not_step1 (by omega) hn ha htag), ite_eq_right (not_step2 (by omega) hn ha htag),
    dite_eq_left hm, ite_eq_left ((brauerStep_l4Depth1Adm3_iff hm hn ha).mpr (Or.inl rfl)),
    dite_eq_left (by simp [g]), zero_add, zero_add, stableDim_predAddFirstCol_cast_one _ _ rfl]
  simp only [g, l4ModTriple3_pos, l4ModTriple3_neg, addFirstColBox_hookTwoDiagram,
    standardCount_hookTwoDiagram, show m - 3 + 1 + 1 = m - 1 by omega,
    show n - 3 + 1 = n - 2 by omega]
  zify [show 1 ≤ m by omega, show 1 ≤ n by omega, show 2 ≤ n by omega]; ring

/-- `δ_{m, n, m + n - 4}(γ₄) = m - 1` (`L1500`). -/
theorem deltaMod_l4ModTriple4 (m n : ℕ) (hm : 4 ≤ m) (hn : 5 ≤ n) :
    deltaMod m n (m + n - 4) (l4ModTriple4 m n hm (by omega)) = m - 1 := by
  let g := l4ModTriple4 m n hm (by omega)
  have ha : IsAdmissible (m + n - 4) g := by rw [isAdmissible_def, ht_l4ModTriple4]; omega
  have htag := tag4 hm (by omega : 2 ≤ n)
  rw [← inadmDim_end, inadmDim_l4_depth0_eq (by omega) hn ha,
    ite_eq_right (not_step1 (by omega) hn ha htag), ite_eq_right (not_step2 (by omega) hn ha htag),
    dite_eq_left (by omega : 3 ≤ m),
    ite_eq_left ((brauerStep_l4Depth1Adm3_iff (by omega) hn ha).mpr (Or.inr (Or.inr ⟨hm, rfl⟩))),
    dite_eq_right (by simp [g]; omega), zero_add, zero_add, add_zero]

/-- `2 * δ_{m, n, m + n - 4}(γ₅) = (n - 1) * (n - 2)` (`L1502`). -/
theorem two_mul_deltaMod_l4ModTriple5 (m n : ℕ) (hm : 2 ≤ m) (hn : 5 ≤ n) :
    2 * deltaMod m n (m + n - 4) (l4ModTriple5 m n (by omega) (by omega)) = (n - 1) * (n - 2) := by
  have ha : IsAdmissible (m + n - 4) (l4ModTriple5 m n (by omega) (by omega)) := by
    rw [isAdmissible_def, ht_l4ModTriple5]
  rw [deltaMod_l4_step1_pred hm hn ha (tag5 (by omega : 1 ≤ m) (by omega))
    ((brauerStep_l4Depth1Adm1_iff hm hn ha).mpr (Or.inl rfl)) rfl (ht_l4ModTriple5 _ _ _ _)]
  simp only [l4ModTriple5_pos, l4ModTriple5_neg, addFirstColBox_ofPartition_ones,
    standardCount_ofPartition_ones, one_mul, mul_add]
  rw [two_mul_standardCount_hookThreeDiagram, show n - 4 + 2 = n - 2 by omega,
    show n - 4 + 1 = n - 3 by omega]
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega]; ring
/-- `δ_{m, n, m + n - 4}(γ₅) = (n - 1) * (n - 2) / 2` (`L1502`). -/
theorem deltaMod_l4ModTriple5 (m n : ℕ) (hm : 2 ≤ m) (hn : 5 ≤ n) :
    deltaMod m n (m + n - 4) (l4ModTriple5 m n (by omega) (by omega)) =
      (n - 1) * (n - 2) / 2 := by
  have h := two_mul_deltaMod_l4ModTriple5 m n hm hn; omega

/-- `2 * δ_{m, n, m + n - 4}(γ₆) = n * (n - 3)` (`L1503`). -/
theorem two_mul_deltaMod_l4ModTriple6 (m n : ℕ) (hm : 2 ≤ m) (hn : 5 ≤ n) :
    2 * deltaMod m n (m + n - 4) (l4ModTriple6 m n (by omega) hn) = n * (n - 3) := by
  have ha : IsAdmissible (m + n - 4) (l4ModTriple6 m n (by omega) hn) := by
    rw [isAdmissible_def, ht_l4ModTriple6]
  rw [deltaMod_l4_step1_pred hm hn ha (tag6 (by omega : 1 ≤ m) hn)
    ((brauerStep_l4Depth1Adm1_iff hm hn ha).mpr (Or.inr (Or.inl rfl))) rfl
    (ht_l4ModTriple6 _ _ _ _)]
  simp only [l4ModTriple6_pos, l4ModTriple6_neg, addFirstColBox_ofPartition_ones,
    standardCount_ofPartition_ones, one_mul, mul_add]
  rw [two_mul_standardCount_twoColTwoDiagram, show n - 5 + 4 = n - 1 by omega,
    show n - 5 + 1 = n - 4 by omega]
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega]; ring
/-- `δ_{m, n, m + n - 4}(γ₆) = n * (n - 3) / 2` (`L1503`). -/
theorem deltaMod_l4ModTriple6 (m n : ℕ) (hm : 2 ≤ m) (hn : 5 ≤ n) :
    deltaMod m n (m + n - 4) (l4ModTriple6 m n (by omega) hn) = n * (n - 3) / 2 := by
  have h := two_mul_deltaMod_l4ModTriple6 m n hm hn; omega

/-- `δ_{m, n, m + n - 4}(γ₇) = n - 1` (`L1506`). -/
theorem deltaMod_l4ModTriple7 (m n : ℕ) (hm : 2 ≤ m) (hn : 5 ≤ n) :
    deltaMod m n (m + n - 4) (l4ModTriple7 m n hm (by omega)) = n - 1 := by
  let g := l4ModTriple7 m n hm (by omega)
  have ha : IsAdmissible (m + n - 4) g := by rw [isAdmissible_def, ht_l4ModTriple7]; omega
  have htag := tag7 hm (by omega : 4 ≤ n)
  rw [← inadmDim_end, inadmDim_l4_depth0_eq hm hn ha,
    ite_eq_left ((brauerStep_l4Depth1Adm1_iff hm hn ha).mpr (Or.inr (Or.inr rfl))),
    ite_eq_left ((brauerStep_l4Depth1Adm2_iff hm hn ha).mpr (Or.inl rfl)),
    ite_step3_zero hn ha htag, dite_eq_right (by simp [g]; omega), add_zero, add_zero]; omega

private lemma deltaMod_l4_8 {m n : ℕ} (hm : 2 ≤ m) (hn : 5 ≤ n) :
    deltaMod m n (m + n - 4) (l4ModTriple8 m n hm (by omega)) =
      1 + (if 3 ≤ m then m - 1 else 0) + m * (n - 1) := by
  let g := l4ModTriple8 m n hm (by omega)
  have ha : IsAdmissible (m + n - 4) g := by rw [isAdmissible_def, ht_l4ModTriple8]
  have htag := tag8 hm (by omega : 2 ≤ n)
  have h3d : (if hm3 : 3 ≤ m then
      if BrauerStep m (l4Depth1Adm3 m n hm3 (by omega))
          (g.cast rfl (by omega : n = (n - 1) + 1)) then m - 1 else 0 else 0) =
      if 3 ≤ m then m - 1 else 0 := by
    by_cases hm3 : 3 ≤ m
    · rw [dite_eq_left hm3,
        ite_eq_left ((brauerStep_l4Depth1Adm3_iff hm3 hn ha).mpr (Or.inr (Or.inl rfl))),
        ite_eq_left hm3]
    · rw [dite_eq_right hm3, ite_eq_right hm3]
  rw [← inadmDim_end, inadmDim_l4_depth0_eq hm hn ha, ite_eq_right (not_step1 hm hn ha htag),
    ite_eq_left ((brauerStep_l4Depth1Adm2_iff hm hn ha).mpr (Or.inr (Or.inl rfl))), h3d,
    dite_eq_left (by simp [g]), zero_add, stableDim_predAddFirstCol_cast_two _ _ rfl]
  simp [g, addFirstColBox_ofPartition_ones, standardCount_ofPartition_ones]

/-- `δ_{m, n, m + n - 4}(γ₈) = m * n` (`L1507`). -/
theorem deltaMod_l4ModTriple8 (m n : ℕ) (hm : 3 ≤ m) (hn : 5 ≤ n) :
    deltaMod m n (m + n - 4) (l4ModTriple8 m n (by omega) (by omega)) = m * n := by
  rw [deltaMod_l4_8 (by omega) hn, ite_eq_left hm]
  zify [show 1 ≤ m by omega, show 1 ≤ n by omega]; ring

/-- `δ_{m, n, m + n - 4}(γ₉) = 1` (`L1508`). -/
theorem deltaMod_l4ModTriple9 (m n : ℕ) (hm : 3 ≤ m) (hn : 5 ≤ n) :
    deltaMod m n (m + n - 4) (l4ModTriple9 m n hm (by omega)) = 1 := by
  let g := l4ModTriple9 m n hm (by omega)
  have ha : IsAdmissible (m + n - 4) g := by rw [isAdmissible_def, ht_l4ModTriple9]; omega
  have htag := tag9 hm (by omega : 3 ≤ n)
  rw [← inadmDim_end, inadmDim_l4_depth0_eq (by omega) hn ha,
    ite_eq_right (not_step1 (by omega) hn ha htag),
    ite_eq_left ((brauerStep_l4Depth1Adm2_iff (by omega) hn ha).mpr (Or.inr (Or.inr ⟨hm, rfl⟩))),
    ite_step3_zero hn ha htag, dite_eq_right (by simp [g]; omega), zero_add, add_zero, add_zero]

private lemma pos_of_two_mul_eq_mul {d a b : ℕ} (h : 2 * d = a * b) (ha : 0 < a) (hb : 0 < b) :
    0 < d := by have := Nat.mul_pos ha hb; omega

private lemma isMod_l4_general_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 5 ≤ n) (γ : BrauerTriple m n) :
    IsMod m n (m + n - 4) γ ↔
      (∃ hm4 : 4 ≤ m, γ = l4ModTriple1 m n hm4 (by omega)) ∨
      (∃ hm5 : 5 ≤ m, γ = l4ModTriple2 m n hm5 (by omega)) ∨
      (∃ hm3 : 3 ≤ m, γ = l4ModTriple3 m n hm3 (by omega)) ∨
      (∃ hm4 : 4 ≤ m, γ = l4ModTriple4 m n hm4 (by omega)) ∨
      γ = l4ModTriple5 m n (by omega) (by omega) ∨ γ = l4ModTriple6 m n (by omega) hn ∨
      γ = l4ModTriple7 m n hm (by omega) ∨ γ = l4ModTriple8 m n hm (by omega) ∨
      (∃ hm3 : 3 ≤ m, γ = l4ModTriple9 m n hm3 (by omega)) := by
  rw [isMod_iff_inadmDim_pos]; refine ⟨?_, ?_⟩
  · rintro ⟨hadm, hpos⟩; rw [inadmDim_l4_depth0_eq hm hn hadm] at hpos
    by_cases hs1 : BrauerStep m (l4Depth1Adm1 m n (by omega) (by omega))
        (γ.cast rfl (by omega : n = (n - 1) + 1))
    · rcases (brauerStep_l4Depth1Adm1_iff hm hn hadm).mp hs1 with rfl | rfl | rfl <;> tauto
    rw [ite_eq_right hs1, zero_add] at hpos
    by_cases hs2 : BrauerStep m (l4Depth1Adm2 m n hm (by omega))
        (γ.cast rfl (by omega : n = (n - 1) + 1))
    · rcases (brauerStep_l4Depth1Adm2_iff hm hn hadm).mp hs2 with rfl | rfl | ⟨hm3, rfl⟩ <;> tauto
    rw [ite_eq_right hs2, zero_add] at hpos
    by_cases hs3 : ∃ hm3 : 3 ≤ m, BrauerStep m (l4Depth1Adm3 m n hm3 (by omega))
        (γ.cast rfl (by omega : n = (n - 1) + 1))
    · rcases hs3 with ⟨hm3, hs3⟩
      rcases (brauerStep_l4Depth1Adm3_iff hm3 hn hadm).mp hs3 with rfl | rfl | ⟨hm4, rfl⟩ <;>
        first | exact Or.inr (Or.inr (Or.inl ⟨hm3, rfl⟩)) |
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hm4, rfl⟩))) | tauto
    · have hz3 : (if hm3 : 3 ≤ m then if BrauerStep m (l4Depth1Adm3 m n hm3 (by omega))
          (γ.cast rfl (by omega : n = (n - 1) + 1)) then m - 1 else 0 else 0) = 0 := by
        split_ifs with hm3 h3 <;> [exact False.elim (hs3 ⟨hm3, h3⟩); rfl; rfl]
      rw [hz3, zero_add] at hpos
      have hc : 0 < γ.k ∧ ht γ = m + n - 4 := by
        by_contra hnc; rw [dite_eq_right hnc] at hpos; simp at hpos
      rcases (l4PredCond_iff hm hn γ).mp hc with
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl <;> tauto
  · rintro (⟨hm4, rfl⟩ | ⟨hm5, rfl⟩ | ⟨hm3, rfl⟩ | ⟨hm4, rfl⟩ | rfl | rfl | rfl | rfl |
        ⟨hm3, rfl⟩) <;> rw [inadmDim_end]
    · exact ⟨by rw [isAdmissible_def, ht_l4ModTriple1], pos_of_two_mul_eq_mul
        (two_mul_deltaMod_l4ModTriple1 m n hm4 hn) (by omega) (by omega)⟩
    · exact ⟨by rw [isAdmissible_def, ht_l4ModTriple2], pos_of_two_mul_eq_mul
        (two_mul_deltaMod_l4ModTriple2 m n hm5 hn) (by omega) (by omega)⟩
    · exact ⟨by rw [isAdmissible_def, ht_l4ModTriple3],
        by rw [deltaMod_l4ModTriple3 m n hm3 hn]; exact Nat.mul_pos (by omega) (by omega)⟩
    · exact ⟨by rw [isAdmissible_def, ht_l4ModTriple4]; omega,
        by rw [deltaMod_l4ModTriple4 m n hm4 hn]; omega⟩
    · exact ⟨by rw [isAdmissible_def, ht_l4ModTriple5], pos_of_two_mul_eq_mul
        (two_mul_deltaMod_l4ModTriple5 m n hm hn) (by omega) (by omega)⟩
    · exact ⟨by rw [isAdmissible_def, ht_l4ModTriple6], pos_of_two_mul_eq_mul
        (two_mul_deltaMod_l4ModTriple6 m n hm hn) (by omega) (by omega)⟩
    · exact ⟨by rw [isAdmissible_def, ht_l4ModTriple7]; omega,
        by rw [deltaMod_l4ModTriple7 m n hm hn]; omega⟩
    · exact ⟨by rw [isAdmissible_def, ht_l4ModTriple8], by rw [deltaMod_l4_8 hm hn]; omega⟩
    · exact ⟨by rw [isAdmissible_def, ht_l4ModTriple9]; omega,
        by rw [deltaMod_l4ModTriple9 m n hm3 hn]; omega⟩

private lemma deficitTerm_eq_sub_int (m n N : ℕ) (γ : BrauerTriple m n) :
    ((stableDim γ ^ 2 - (stableDim γ - deltaMod m n N γ) ^ 2 : ℕ) : ℤ) =
      2 * (stableDim γ : ℤ) * deltaMod m n N γ - (deltaMod m n N γ : ℤ) ^ 2 := by
  have h := admissiblePathCount_add_deltaMod m n N γ
  rw [pathCount_eq_stableDim] at h; exact deficitTerm_eq_sq_sub _ _ (by omega)

private lemma deficitTerm_of {m n N d δ : ℕ} {γ : BrauerTriple m n}
    (hd : stableDim γ = d) (hl : deltaMod m n N γ = δ) :
    ((stableDim γ ^ 2 - (stableDim γ - deltaMod m n N γ) ^ 2 : ℕ) : ℤ) =
      2 * (d : ℤ) * δ - (δ : ℤ) ^ 2 := by rw [deficitTerm_eq_sub_int, hd, hl]
private lemma two_mul_deficitTerm_of {m n N d2 δ : ℕ} {γ : BrauerTriple m n}
    (hd : 2 * stableDim γ = d2) (hl : deltaMod m n N γ = δ) :
    2 * ((stableDim γ ^ 2 - (stableDim γ - deltaMod m n N γ) ^ 2 : ℕ) : ℤ) =
      2 * (d2 : ℤ) * δ - 2 * (δ : ℤ) ^ 2 := by
  rw [deficitTerm_eq_sub_int]; push_cast [← hd, ← hl]; ring
private lemma four_mul_deficitTerm_of {m n N d2 δ2 : ℕ} {γ : BrauerTriple m n}
    (hd : 2 * stableDim γ = d2) (hl : 2 * deltaMod m n N γ = δ2) :
    4 * ((stableDim γ ^ 2 - (stableDim γ - deltaMod m n N γ) ^ 2 : ℕ) : ℤ) =
      2 * (d2 : ℤ) * δ2 - (δ2 : ℤ) ^ 2 := by
  rw [deficitTerm_eq_sub_int]; push_cast [← hd, ← hl]; ring
private lemma four_mul_deficitTerm_of_r {m n N d δ2 : ℕ} {γ : BrauerTriple m n}
    (hd : stableDim γ = d) (hl : 2 * deltaMod m n N γ = δ2) :
    4 * ((stableDim γ ^ 2 - (stableDim γ - deltaMod m n N γ) ^ 2 : ℕ) : ℤ) =
      4 * (d : ℤ) * δ2 - (δ2 : ℤ) ^ 2 := by
  rw [deficitTerm_eq_sub_int]; push_cast [← hd, ← hl]; ring
private lemma three_mul_deficitTerm_of {m n N d6 δ : ℕ} {γ : BrauerTriple m n}
    (hd : 6 * stableDim γ = d6) (hl : deltaMod m n N γ = δ) :
    3 * ((stableDim γ ^ 2 - (stableDim γ - deltaMod m n N γ) ^ 2 : ℕ) : ℤ) =
      (d6 : ℤ) * δ - 3 * (δ : ℤ) ^ 2 := by
  rw [deficitTerm_eq_sub_int]; push_cast [← hd, ← hl]; ring

end L4Recursion

/-! ### 3. Case 5.3.1: `B_N(2, n)` and `N = n - 2` (`5 ≤ n`, `L1261–1356`) -/

section Case531

/-- Modified triple `γ₁ = (1, [1], [3, 1^{n-4}])` in `B_{n-2}(2, n)` (`5 ≤ n`, `L1264`). -/
def l4_2nModTriple1 (n : ℕ) (hn : 5 ≤ n) : BrauerTriple 2 n :=
  l4ModTriple5 2 n (by omega) (by omega)
/-- Modified triple `γ₂ = (1, [1], [2^2, 1^{n-5}])` in `B_{n-2}(2, n)` (`5 ≤ n`, `L1265`,
correcting the printed `1^{n-3}` typo). -/
def l4_2nModTriple2 (n : ℕ) (hn : 5 ≤ n) : BrauerTriple 2 n := l4ModTriple6 2 n (by omega) hn
/-- Modified triple `γ₃ = (2, ∅, [2, 1^{n-4}])` in `B_{n-2}(2, n)` (`5 ≤ n`, `L1266`). -/
def l4_2nModTriple3 (n : ℕ) (hn : 5 ≤ n) : BrauerTriple 2 n := l4ModTriple7 2 n le_rfl (by omega)
/-- Modified triple `γ₄ = (2, ∅, [1^{n-2}])` in `B_{n-2}(2, n)` (`5 ≤ n`, `L1267`). -/
def l4_2nModTriple4 (n : ℕ) (hn : 5 ≤ n) : BrauerTriple 2 n := l4ModTriple8 2 n le_rfl (by omega)

theorem l4_2nModTriple1_def (n : ℕ) (hn : 5 ≤ n) :
    l4_2nModTriple1 n hn = l4ModTriple5 2 n (by omega) (by omega) := by rfl
theorem l4_2nModTriple2_def (n : ℕ) (hn : 5 ≤ n) :
    l4_2nModTriple2 n hn = l4ModTriple6 2 n (by omega) hn := by rfl
theorem l4_2nModTriple3_def (n : ℕ) (hn : 5 ≤ n) :
    l4_2nModTriple3 n hn = l4ModTriple7 2 n le_rfl (by omega) := by rfl
theorem l4_2nModTriple4_def (n : ℕ) (hn : 5 ≤ n) :
    l4_2nModTriple4 n hn = l4ModTriple8 2 n le_rfl (by omega) := by rfl

/-- `d_{2, n}(γ₁) = n * (n - 2) * (n - 3)` (`L1279`). -/
theorem stableDim_l4_2nModTriple1 (n : ℕ) (hn : 5 ≤ n) :
    stableDim (l4_2nModTriple1 n hn) = n * (n - 2) * (n - 3) := by
  have h := two_mul_stableDim_l4ModTriple5 2 n (by omega) (by omega)
  rw [l4_2nModTriple1_def]; exact Nat.eq_of_mul_eq_mul_left zero_lt_two (by rw [h]; ring)
/-- `d_{2, n}(γ₂) = n * (n - 1) * (n - 4)` (`L1280`). -/
theorem stableDim_l4_2nModTriple2 (n : ℕ) (hn : 5 ≤ n) :
    stableDim (l4_2nModTriple2 n hn) = n * (n - 1) * (n - 4) := by
  have h := two_mul_stableDim_l4ModTriple6 2 n (by omega) hn
  rw [l4_2nModTriple2_def]; exact Nat.eq_of_mul_eq_mul_left zero_lt_two (by rw [h]; ring)
/-- `d_{2, n}(γ₃) = n * (n - 1) * (n - 3)` (`L1281`). -/
theorem stableDim_l4_2nModTriple3 (n : ℕ) (hn : 5 ≤ n) :
    stableDim (l4_2nModTriple3 n hn) = n * (n - 1) * (n - 3) := by
  have h := two_mul_stableDim_l4ModTriple7 2 n le_rfl (by omega)
  rw [l4_2nModTriple3_def]
  exact Nat.eq_of_mul_eq_mul_left zero_lt_two (by rw [h]; simp; ring)
/-- `d_{2, n}(γ₄) = n * (n - 1)` (`L1282`). -/
theorem stableDim_l4_2nModTriple4 (n : ℕ) (hn : 5 ≤ n) :
    stableDim (l4_2nModTriple4 n hn) = n * (n - 1) := by
  have h := two_mul_stableDim_l4ModTriple8 2 n le_rfl (by omega)
  rw [l4_2nModTriple4_def]
  exact Nat.eq_of_mul_eq_mul_left zero_lt_two (by rw [h]; simp; ring)

/-- `2 * δ_{2, n, n - 2}(γ₁) = (n - 1) * (n - 2)` (`L1292`). -/
theorem two_mul_deltaMod_l4_2n_triple1 (n : ℕ) (hn : 5 ≤ n) :
    2 * deltaMod 2 n (n - 2) (l4_2nModTriple1 n hn) = (n - 1) * (n - 2) := by
  have h := two_mul_deltaMod_l4ModTriple5 2 n le_rfl hn
  rwa [← l4_2nModTriple1_def n hn, show 2 + n - 4 = n - 2 by omega] at h
/-- `δ_{2, n, n - 2}(γ₁) = (n^2 - 3*n + 2) / 2` (`L1292`). -/
theorem deltaMod_l4_2n_triple1 (n : ℕ) (hn : 5 ≤ n) :
    deltaMod 2 n (n - 2) (l4_2nModTriple1 n hn) = (n ^ 2 - 3 * n + 2) / 2 := by
  have h := two_mul_deltaMod_l4_2n_triple1 n hn; have hsq : 3 * n ≤ n ^ 2 := by nlinarith
  have : (n - 1) * (n - 2) = n ^ 2 - 3 * n + 2 := by
    zify [hsq, show 1 ≤ n by omega, show 2 ≤ n by omega]; ring
  omega
/-- `2 * δ_{2, n, n - 2}(γ₂) = n * (n - 3)` (`L1295`). -/
theorem two_mul_deltaMod_l4_2n_triple2 (n : ℕ) (hn : 5 ≤ n) :
    2 * deltaMod 2 n (n - 2) (l4_2nModTriple2 n hn) = n * (n - 3) := by
  have h := two_mul_deltaMod_l4ModTriple6 2 n le_rfl hn
  rwa [← l4_2nModTriple2_def n hn, show 2 + n - 4 = n - 2 by omega] at h
/-- `δ_{2, n, n - 2}(γ₂) = n * (n - 3) / 2` (`L1295`). -/
theorem deltaMod_l4_2n_triple2 (n : ℕ) (hn : 5 ≤ n) :
    deltaMod 2 n (n - 2) (l4_2nModTriple2 n hn) = n * (n - 3) / 2 := by
  have h := two_mul_deltaMod_l4_2n_triple2 n hn; omega
/-- `δ_{2, n, n - 2}(γ₃) = n - 1` (`L1296`). -/
theorem deltaMod_l4_2n_triple3 (n : ℕ) (hn : 5 ≤ n) :
    deltaMod 2 n (n - 2) (l4_2nModTriple3 n hn) = n - 1 := by
  have h := deltaMod_l4ModTriple7 2 n le_rfl hn
  rwa [← l4_2nModTriple3_def n hn, show 2 + n - 4 = n - 2 by omega] at h
/-- `δ_{2, n, n - 2}(γ₄) = 2 * n - 1` (`L1299`). -/
theorem deltaMod_l4_2n_triple4 (n : ℕ) (hn : 5 ≤ n) :
    deltaMod 2 n (n - 2) (l4_2nModTriple4 n hn) = 2 * n - 1 := by
  have h := deltaMod_l4_8 le_rfl hn
  rw [l4_2nModTriple4_def, show n - 2 = 2 + n - 4 by omega, h, ite_eq_right (by omega)]; omega

/-- Characterization of `Mod(2, n, n - 2)` for `5 ≤ n` (`L1262–1268`). -/
theorem isMod_l4_2n_iff (n : ℕ) (hn : 5 ≤ n) (γ : BrauerTriple 2 n) :
    IsMod 2 n (n - 2) γ ↔ γ = l4_2nModTriple1 n hn ∨ γ = l4_2nModTriple2 n hn ∨
      γ = l4_2nModTriple3 n hn ∨ γ = l4_2nModTriple4 n hn := by
  rw [show n - 2 = 2 + n - 4 by omega, isMod_l4_general_iff le_rfl hn, l4_2nModTriple1_def,
    l4_2nModTriple2_def, l4_2nModTriple3_def, l4_2nModTriple4_def]
  refine ⟨?_, ?_⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | h | h | h | h | ⟨h, _⟩) <;> first | omega | tauto
  · rintro (rfl | rfl | rfl | rfl) <;> tauto

/-- Exact deficit polynomial (`\eqref{eq:2nN=n-2}`):
`2 * Δ(2, n; n - 2) = 4*n^5 - 29*n^4 + 78*n^3 - 85*n^2 + 34*n - 6` (`5 ≤ n`). -/
theorem deficitDelta_l4_2n_eq_int (n : ℕ) (hn : 5 ≤ n) :
    2 * (deficitDelta 2 n (n - 2) : ℤ) =
      4 * (n : ℤ) ^ 5 - 29 * (n : ℤ) ^ 4 + 78 * (n : ℤ) ^ 3 -
        85 * (n : ℤ) ^ 2 + 34 * (n : ℤ) - 6 := by
  classical
  let g1 := l4_2nModTriple1 n hn; let g2 := l4_2nModTriple2 n hn
  let g3 := l4_2nModTriple3 n hn; let g4 := l4_2nModTriple4 n hn
  have hnd : [g1, g2, g3, g4].Nodup := List.Nodup.of_map tripleTag (by
    simp only [g1, g2, g3, g4, l4_2nModTriple1_def, l4_2nModTriple2_def, l4_2nModTriple3_def,
      l4_2nModTriple4_def, List.map_cons, List.map_nil, tag5, tag6, tag7, tag8]; decide)
  rw [deficitDelta_def, sum_ite_eq_list_sum (IsMod 2 n (n - 2))
    (fun γ ↦ stableDim γ ^ 2 - (stableDim γ - deltaMod 2 n (n - 2) γ) ^ 2)
    [g1, g2, g3, g4] (fun γ ↦ by simp [isMod_l4_2n_iff n hn, g1, g2, g3, g4]) hnd]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hz1 := four_mul_deficitTerm_of_r (γ := g1)
    (stableDim_l4_2nModTriple1 n hn) (two_mul_deltaMod_l4_2n_triple1 n hn)
  have hz2 := four_mul_deficitTerm_of_r (γ := g2)
    (stableDim_l4_2nModTriple2 n hn) (two_mul_deltaMod_l4_2n_triple2 n hn)
  have hz3 := deficitTerm_of (γ := g3)
    (stableDim_l4_2nModTriple3 n hn) (deltaMod_l4_2n_triple3 n hn)
  have hz4 := deficitTerm_of (γ := g4)
    (stableDim_l4_2nModTriple4 n hn) (deltaMod_l4_2n_triple4 n hn)
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
    show 1 ≤ 2 * n by omega] at hz1 hz2 hz3 hz4
  refine mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) ?_; push_cast
  linear_combination 2 * hz1 + 2 * hz2 + 8 * hz3 + 8 * hz4

/-- Natural-number form of `\eqref{eq:2nN=n-2}` (`5 ≤ n`). -/
theorem deficitDelta_l4_2n_eq (n : ℕ) (hn : 5 ≤ n) :
    deficitDelta 2 n (n - 2) =
      (4 * n ^ 5 + 78 * n ^ 3 + 34 * n - (29 * n ^ 4 + 85 * n ^ 2 + 6)) / 2 := by
  have hz := deficitDelta_l4_2n_eq_int n hn
  have hle : 29 * n ^ 4 + 85 * n ^ 2 + 6 ≤ 4 * n ^ 5 + 78 * n ^ 3 + 34 * n := by zify; linarith
  have h2 : 2 * deficitDelta 2 n (n - 2) =
      4 * n ^ 5 + 78 * n ^ 3 + 34 * n - (29 * n ^ 4 + 85 * n ^ 2 + 6) := by zify [hle]; linarith
  omega

/-- Check sequence for `B_{n-2}(2, n)` (`5 ≤ n ≤ 14`, `L1352`). -/
theorem deficitDelta_l4_2n_seq :
    (List.range' 5 10).map (fun n ↦ deficitDelta 2 n (n - 2)) =
      [1082, 3753, 10210, 23525, 48102, 89917, 156758, 258465, 407170, 617537] := by
  rw [List.map_congr_left (g := fun n ↦
    (4 * n ^ 5 + 78 * n ^ 3 + 34 * n - (29 * n ^ 4 + 85 * n ^ 2 + 6)) / 2) fun n hn ↦
    deficitDelta_l4_2n_eq n (by simp at hn; omega)]
  decide

end Case531

/-! ### 4. Case 5.3.2: `B_N(3, n)` and `N = n - 1` (`5 ≤ n`, `L1358–1461`) -/

section Case532

/-- Modified triple `γ₁ = (1, [2], [2, 1^{n-3}])` in `B_{n-1}(3, n)` (`5 ≤ n`, `L1361`). -/
def l4_3nModTriple1 (n : ℕ) (hn : 5 ≤ n) : BrauerTriple 3 n := l4ModTriple3 3 n le_rfl (by omega)
/-- Modified triple `γ₂ = (1, [1^2], [3, 1^{n-4}])` in `B_{n-1}(3, n)` (`5 ≤ n`, `L1362`). -/
def l4_3nModTriple2 (n : ℕ) (hn : 5 ≤ n) : BrauerTriple 3 n :=
  l4ModTriple5 3 n (by omega) (by omega)
/-- Modified triple `γ₃ = (1, [1^2], [2^2, 1^{n-5}])` in `B_{n-1}(3, n)` (`5 ≤ n`, `L1363`). -/
def l4_3nModTriple3 (n : ℕ) (hn : 5 ≤ n) : BrauerTriple 3 n := l4ModTriple6 3 n (by omega) hn
/-- Modified triple `γ₄ = (2, [1], [2, 1^{n-4}])` in `B_{n-1}(3, n)` (`5 ≤ n`, `L1364`). -/
def l4_3nModTriple4 (n : ℕ) (hn : 5 ≤ n) : BrauerTriple 3 n :=
  l4ModTriple7 3 n (by omega) (by omega)
/-- Modified triple `γ₅ = (2, [1], [1^{n-2}])` in `B_{n-1}(3, n)` (`5 ≤ n`, `L1365`). -/
def l4_3nModTriple5 (n : ℕ) (hn : 5 ≤ n) : BrauerTriple 3 n :=
  l4ModTriple8 3 n (by omega) (by omega)
/-- Modified triple `γ₆ = (3, ∅, [1^{n-3}])` in `B_{n-1}(3, n)` (`5 ≤ n`, `L1366`). -/
def l4_3nModTriple6 (n : ℕ) (hn : 5 ≤ n) : BrauerTriple 3 n := l4ModTriple9 3 n le_rfl (by omega)

theorem l4_3nModTriple1_def (n : ℕ) (hn : 5 ≤ n) :
    l4_3nModTriple1 n hn = l4ModTriple3 3 n le_rfl (by omega) := by rfl
theorem l4_3nModTriple2_def (n : ℕ) (hn : 5 ≤ n) :
    l4_3nModTriple2 n hn = l4ModTriple5 3 n (by omega) (by omega) := by rfl
theorem l4_3nModTriple3_def (n : ℕ) (hn : 5 ≤ n) :
    l4_3nModTriple3 n hn = l4ModTriple6 3 n (by omega) hn := by rfl
theorem l4_3nModTriple4_def (n : ℕ) (hn : 5 ≤ n) :
    l4_3nModTriple4 n hn = l4ModTriple7 3 n (by omega) (by omega) := by rfl
theorem l4_3nModTriple5_def (n : ℕ) (hn : 5 ≤ n) :
    l4_3nModTriple5 n hn = l4ModTriple8 3 n (by omega) (by omega) := by rfl
theorem l4_3nModTriple6_def (n : ℕ) (hn : 5 ≤ n) :
    l4_3nModTriple6 n hn = l4ModTriple9 3 n le_rfl (by omega) := by rfl

/-- `d_{3, n}(γ₁) = 3 * n * (n - 2)` (`L1370`). -/
theorem stableDim_l4_3nModTriple1 (n : ℕ) (hn : 5 ≤ n) :
    stableDim (l4_3nModTriple1 n hn) = 3 * n * (n - 2) := by
  rw [l4_3nModTriple1_def, stableDim_l4ModTriple3, show (3 : ℕ) - 2 = 1 from rfl, mul_one]
/-- `2 * d_{3, n}(γ₂) = 3 * n * (n - 2) * (n - 3)` (`L1371`). -/
theorem two_mul_stableDim_l4_3nModTriple2 (n : ℕ) (hn : 5 ≤ n) :
    2 * stableDim (l4_3nModTriple2 n hn) = 3 * n * (n - 2) * (n - 3) := by
  rw [l4_3nModTriple2_def, two_mul_stableDim_l4ModTriple5]; ring
/-- `d_{3, n}(γ₂) = 3 * n * (n - 2) * (n - 3) / 2` (`L1371`). -/
theorem stableDim_l4_3nModTriple2 (n : ℕ) (hn : 5 ≤ n) :
    stableDim (l4_3nModTriple2 n hn) = 3 * n * (n - 2) * (n - 3) / 2 := by
  have h := two_mul_stableDim_l4_3nModTriple2 n hn; omega
/-- `2 * d_{3, n}(γ₃) = 3 * n * (n - 1) * (n - 4)` (`L1372`). -/
theorem two_mul_stableDim_l4_3nModTriple3 (n : ℕ) (hn : 5 ≤ n) :
    2 * stableDim (l4_3nModTriple3 n hn) = 3 * n * (n - 1) * (n - 4) := by
  rw [l4_3nModTriple3_def, two_mul_stableDim_l4ModTriple6]
/-- `d_{3, n}(γ₃) = 3 * n * (n - 1) * (n - 4) / 2` (`L1372`). -/
theorem stableDim_l4_3nModTriple3 (n : ℕ) (hn : 5 ≤ n) :
    stableDim (l4_3nModTriple3 n hn) = 3 * n * (n - 1) * (n - 4) / 2 := by
  have h := two_mul_stableDim_l4_3nModTriple3 n hn; omega
/-- `d_{3, n}(γ₄) = 3 * n * (n - 1) * (n - 3)` (`L1373`). -/
theorem stableDim_l4_3nModTriple4 (n : ℕ) (hn : 5 ≤ n) :
    stableDim (l4_3nModTriple4 n hn) = 3 * n * (n - 1) * (n - 3) := by
  have h := two_mul_stableDim_l4ModTriple7 3 n (by omega) (by omega)
  rw [l4_3nModTriple4_def]
  exact Nat.eq_of_mul_eq_mul_left zero_lt_two (by rw [h]; simp; ring)
/-- `d_{3, n}(γ₅) = 3 * n * (n - 1)` (`L1374`). -/
theorem stableDim_l4_3nModTriple5 (n : ℕ) (hn : 5 ≤ n) :
    stableDim (l4_3nModTriple5 n hn) = 3 * n * (n - 1) := by
  have h := two_mul_stableDim_l4ModTriple8 3 n (by omega) (by omega)
  rw [l4_3nModTriple5_def]
  exact Nat.eq_of_mul_eq_mul_left zero_lt_two (by rw [h]; simp; ring)
/-- `d_{3, n}(γ₆) = n * (n - 1) * (n - 2)` (`L1375`). -/
theorem stableDim_l4_3nModTriple6 (n : ℕ) (hn : 5 ≤ n) :
    stableDim (l4_3nModTriple6 n hn) = n * (n - 1) * (n - 2) := by
  have h := six_mul_stableDim_l4ModTriple9 3 n le_rfl (by omega)
  rw [l4_3nModTriple6_def]
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 6) (by rw [h]; simp; ring)

/-- `δ_{3, n, n - 1}(γ₁) = 2 * (n - 1)` (`L1391`). -/
theorem deltaMod_l4_3n_triple1 (n : ℕ) (hn : 5 ≤ n) :
    deltaMod 3 n (n - 1) (l4_3nModTriple1 n hn) = 2 * (n - 1) := by
  have h := deltaMod_l4ModTriple3 3 n le_rfl hn
  rwa [← l4_3nModTriple1_def, show 3 + n - 4 = n - 1 by omega] at h
/-- `2 * δ_{3, n, n - 1}(γ₂) = (n - 1) * (n - 2)` (`L1394`). -/
theorem two_mul_deltaMod_l4_3n_triple2 (n : ℕ) (hn : 5 ≤ n) :
    2 * deltaMod 3 n (n - 1) (l4_3nModTriple2 n hn) = (n - 1) * (n - 2) := by
  have h := two_mul_deltaMod_l4ModTriple5 3 n (by omega) hn
  rwa [← l4_3nModTriple2_def, show 3 + n - 4 = n - 1 by omega] at h
/-- `δ_{3, n, n - 1}(γ₂) = (n - 1) * (n - 2) / 2` (`L1394`). -/
theorem deltaMod_l4_3n_triple2 (n : ℕ) (hn : 5 ≤ n) :
    deltaMod 3 n (n - 1) (l4_3nModTriple2 n hn) = (n - 1) * (n - 2) / 2 := by
  have h := two_mul_deltaMod_l4_3n_triple2 n hn; omega
/-- `2 * δ_{3, n, n - 1}(γ₃) = n * (n - 3)` (`L1397`). -/
theorem two_mul_deltaMod_l4_3n_triple3 (n : ℕ) (hn : 5 ≤ n) :
    2 * deltaMod 3 n (n - 1) (l4_3nModTriple3 n hn) = n * (n - 3) := by
  have h := two_mul_deltaMod_l4ModTriple6 3 n (by omega) hn
  rwa [← l4_3nModTriple3_def, show 3 + n - 4 = n - 1 by omega] at h
/-- `δ_{3, n, n - 1}(γ₃) = n * (n - 3) / 2` (`L1397`). -/
theorem deltaMod_l4_3n_triple3 (n : ℕ) (hn : 5 ≤ n) :
    deltaMod 3 n (n - 1) (l4_3nModTriple3 n hn) = n * (n - 3) / 2 := by
  have h := two_mul_deltaMod_l4_3n_triple3 n hn; omega
/-- `δ_{3, n, n - 1}(γ₄) = n - 1` (`L1399`). -/
theorem deltaMod_l4_3n_triple4 (n : ℕ) (hn : 5 ≤ n) :
    deltaMod 3 n (n - 1) (l4_3nModTriple4 n hn) = n - 1 := by
  have h := deltaMod_l4ModTriple7 3 n (by omega) hn
  rwa [← l4_3nModTriple4_def, show 3 + n - 4 = n - 1 by omega] at h
/-- `δ_{3, n, n - 1}(γ₅) = 3 * n` (`L1403`). -/
theorem deltaMod_l4_3n_triple5 (n : ℕ) (hn : 5 ≤ n) :
    deltaMod 3 n (n - 1) (l4_3nModTriple5 n hn) = 3 * n := by
  have h := deltaMod_l4_8 (m := 3) (n := n) (by omega) hn
  rw [l4_3nModTriple5_def, show n - 1 = 3 + n - 4 by omega, h, ite_eq_left le_rfl]; omega
/-- `δ_{3, n, n - 1}(γ₆) = 1` (`L1404`). -/
theorem deltaMod_l4_3n_triple6 (n : ℕ) (hn : 5 ≤ n) :
    deltaMod 3 n (n - 1) (l4_3nModTriple6 n hn) = 1 := by
  have h := deltaMod_l4ModTriple9 3 n le_rfl hn
  rwa [← l4_3nModTriple6_def, show 3 + n - 4 = n - 1 by omega] at h

/-- Characterization of `Mod(3, n, n - 1)` for `5 ≤ n` (`L1359–1367`). -/
theorem isMod_l4_3n_iff (n : ℕ) (hn : 5 ≤ n) (γ : BrauerTriple 3 n) :
    IsMod 3 n (n - 1) γ ↔ γ = l4_3nModTriple1 n hn ∨ γ = l4_3nModTriple2 n hn ∨
      γ = l4_3nModTriple3 n hn ∨ γ = l4_3nModTriple4 n hn ∨
      γ = l4_3nModTriple5 n hn ∨ γ = l4_3nModTriple6 n hn := by
  rw [show n - 1 = 3 + n - 4 by omega, isMod_l4_general_iff (by omega) hn,
    l4_3nModTriple1_def, l4_3nModTriple2_def, l4_3nModTriple3_def, l4_3nModTriple4_def,
    l4_3nModTriple5_def, l4_3nModTriple6_def]
  refine ⟨?_, ?_⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | h | h | h | h | ⟨_, h⟩) <;> first | omega | tauto
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> tauto

/-- Exact deficit polynomial (`\eqref{DiagFormula2}`):
`2 * Δ(3, n; n - 1) = 6*n^5 - 37*n^4 + 136*n^3 - 195*n^2 + 82*n - 14` (`5 ≤ n`). -/
theorem deficitDelta_l4_3n_eq_int (n : ℕ) (hn : 5 ≤ n) :
    2 * (deficitDelta 3 n (n - 1) : ℤ) =
      6 * (n : ℤ) ^ 5 - 37 * (n : ℤ) ^ 4 + 136 * (n : ℤ) ^ 3 -
        195 * (n : ℤ) ^ 2 + 82 * (n : ℤ) - 14 := by
  classical
  let g1 := l4_3nModTriple1 n hn; let g2 := l4_3nModTriple2 n hn
  let g3 := l4_3nModTriple3 n hn; let g4 := l4_3nModTriple4 n hn
  let g5 := l4_3nModTriple5 n hn; let g6 := l4_3nModTriple6 n hn
  have hnd : [g1, g2, g3, g4, g5, g6].Nodup := List.Nodup.of_map tripleTag (by
    simp only [g1, g2, g3, g4, g5, g6, l4_3nModTriple1_def, l4_3nModTriple2_def,
      l4_3nModTriple3_def, l4_3nModTriple4_def, l4_3nModTriple5_def, l4_3nModTriple6_def,
      List.map_cons, List.map_nil, tag3, tag5, tag6, tag7, tag8, tag9]; decide)
  rw [deficitDelta_def, sum_ite_eq_list_sum (IsMod 3 n (n - 1))
    (fun γ ↦ stableDim γ ^ 2 - (stableDim γ - deltaMod 3 n (n - 1) γ) ^ 2)
    [g1, g2, g3, g4, g5, g6] (fun γ ↦ by simp [isMod_l4_3n_iff n hn, g1, g2, g3, g4, g5, g6]) hnd]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hz1 := deficitTerm_of (γ := g1)
    (stableDim_l4_3nModTriple1 n hn) (deltaMod_l4_3n_triple1 n hn)
  have hz2 := four_mul_deficitTerm_of (γ := g2)
    (two_mul_stableDim_l4_3nModTriple2 n hn) (two_mul_deltaMod_l4_3n_triple2 n hn)
  have hz3 := four_mul_deficitTerm_of (γ := g3)
    (two_mul_stableDim_l4_3nModTriple3 n hn) (two_mul_deltaMod_l4_3n_triple3 n hn)
  have hz4 := deficitTerm_of (γ := g4)
    (stableDim_l4_3nModTriple4 n hn) (deltaMod_l4_3n_triple4 n hn)
  have hz5 := deficitTerm_of (γ := g5)
    (stableDim_l4_3nModTriple5 n hn) (deltaMod_l4_3n_triple5 n hn)
  have hz6 := deficitTerm_of (γ := g6)
    (stableDim_l4_3nModTriple6 n hn) (deltaMod_l4_3n_triple6 n hn)
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega]
    at hz1 hz2 hz3 hz4 hz5 hz6
  refine mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) ?_; push_cast
  linear_combination 4 * hz1 + hz2 + hz3 + 4 * hz4 + 4 * hz5 + 4 * hz6

/-- Natural-number form of `\eqref{DiagFormula2}` (`5 ≤ n`). -/
theorem deficitDelta_l4_3n_eq (n : ℕ) (hn : 5 ≤ n) :
    deficitDelta 3 n (n - 1) =
      (6 * n ^ 5 + 136 * n ^ 3 + 82 * n - (37 * n ^ 4 + 195 * n ^ 2 + 14)) / 2 := by
  have hz := deficitDelta_l4_3n_eq_int n hn
  have hle : 37 * n ^ 4 + 195 * n ^ 2 + 14 ≤ 6 * n ^ 5 + 136 * n ^ 3 + 82 * n := by zify; linarith
  have h2 : 2 * deficitDelta 3 n (n - 1) =
      6 * n ^ 5 + 136 * n ^ 3 + 82 * n - (37 * n ^ 4 + 195 * n ^ 2 + 14) := by zify [hle]; linarith
  omega

/-- Check sequence for `B_{n-1}(3, n)` (`5 ≤ n ≤ 9`, `L1459`). -/
theorem deficitDelta_l4_3n_seq :
    (List.range' 5 5).map (fun n ↦ deficitDelta 3 n (n - 1)) =
      [4073, 10769, 24829, 51425, 97805] := by
  rw [List.map_congr_left (g := fun n ↦
    (6 * n ^ 5 + 136 * n ^ 3 + 82 * n - (37 * n ^ 4 + 195 * n ^ 2 + 14)) / 2) fun n hn ↦
    deficitDelta_l4_3n_eq n (by simp at hn; omega)]
  decide

end Case532

/-! ### 5. Case 5.3.3: General `B_N(m, n)` and `N = m + n - 4` (`5 ≤ m`, `5 ≤ n`, `L1463–1593`) -/

section Case533

/-- Characterization of `Mod(m, n, m + n - 4)` for `5 ≤ m`, `5 ≤ n` (`L1466–1476`). -/
theorem isMod_l4_iff (m n : ℕ) (hm : 5 ≤ m) (hn : 5 ≤ n) (γ : BrauerTriple m n) :
    IsMod m n (m + n - 4) γ ↔
      γ = l4ModTriple1 m n (by omega) (by omega) ∨ γ = l4ModTriple2 m n hm (by omega) ∨
        γ = l4ModTriple3 m n (by omega) (by omega) ∨
        γ = l4ModTriple4 m n (by omega) (by omega) ∨
        γ = l4ModTriple5 m n (by omega) (by omega) ∨ γ = l4ModTriple6 m n (by omega) hn ∨
        γ = l4ModTriple7 m n (by omega) (by omega) ∨
        γ = l4ModTriple8 m n (by omega) (by omega) ∨
        γ = l4ModTriple9 m n (by omega) (by omega) := by
  rw [isMod_l4_general_iff (by omega) hn]; refine ⟨?_, ?_⟩
  · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | ⟨_, rfl⟩) <;>
      tauto
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      repeat (first | exact Or.inl ⟨by omega, rfl⟩ | exact Or.inl rfl |
        exact ⟨by omega, rfl⟩ | apply Or.inr)

/-- Sharp repair of `\eqref{DiagFormula}` (`5 ≤ m`, `5 ≤ n`): exact symmetric polynomial for
`6 * Δ(m, n; m + n - 4)`. -/
theorem deficitDelta_l4_eq (m n : ℕ) (hm : 5 ≤ m) (hn : 5 ≤ n) :
    6 * (deficitDelta m n (m + n - 4) : ℤ) =
      6 * (m : ℤ) ^ 5 * n + (m : ℤ) ^ 4 * (6 * (n : ℤ) ^ 2 - 54 * n - 3) +
        2 * (m : ℤ) ^ 3 * (10 * n ^ 3 - 39 * n ^ 2 + 92 * n + 9) +
        3 * (m : ℤ) ^ 2 * (2 * n ^ 4 - 26 * n ^ 3 + 68 * n ^ 2 - 84 * n - 15) +
        (m : ℤ) * (6 * n ^ 5 - 54 * n ^ 4 + 184 * n ^ 3 - 252 * n ^ 2 + 140 * n + 42) -
        3 * (n ^ 4 - 6 * n ^ 3 + 15 * n ^ 2 - 14 * n + 12) := by
  classical
  let g1 := l4ModTriple1 m n (by omega) (by omega); let g2 := l4ModTriple2 m n hm (by omega)
  let g3 := l4ModTriple3 m n (by omega) (by omega); let g4 := l4ModTriple4 m n (by omega) (by omega)
  let g5 := l4ModTriple5 m n (by omega) (by omega); let g6 := l4ModTriple6 m n (by omega) hn
  let g7 := l4ModTriple7 m n (by omega) (by omega); let g8 := l4ModTriple8 m n (by omega) (by omega)
  let g9 := l4ModTriple9 m n (by omega) (by omega)
  have hnd : [g1, g2, g3, g4, g5, g6, g7, g8, g9].Nodup := List.Nodup.of_map tripleTag (by
    simp only [g1, g2, g3, g4, g5, g6, g7, g8, g9, List.map_cons, List.map_nil,
      tag1, tag2, tag3, tag4, tag5, tag6, tag7, tag8, tag9]; decide)
  rw [deficitDelta_def, sum_ite_eq_list_sum (IsMod m n (m + n - 4))
    (fun γ ↦ stableDim γ ^ 2 - (stableDim γ - deltaMod m n (m + n - 4) γ) ^ 2)
    [g1, g2, g3, g4, g5, g6, g7, g8, g9]
    (fun γ ↦ by simp [isMod_l4_iff m n hm hn, g1, g2, g3, g4, g5, g6, g7, g8, g9]) hnd]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hz1 := four_mul_deficitTerm_of (γ := g1)
    (two_mul_stableDim_l4ModTriple1 m n (by omega) (by omega))
    (two_mul_deltaMod_l4ModTriple1 m n (by omega) hn)
  have hz2 := four_mul_deficitTerm_of (γ := g2)
    (two_mul_stableDim_l4ModTriple2 m n hm (by omega)) (two_mul_deltaMod_l4ModTriple2 m n hm hn)
  have hz3 := deficitTerm_of (γ := g3)
    (stableDim_l4ModTriple3 m n (by omega) (by omega)) (deltaMod_l4ModTriple3 m n (by omega) hn)
  have hz4 := two_mul_deficitTerm_of (γ := g4)
    (two_mul_stableDim_l4ModTriple4 m n (by omega) (by omega))
    (deltaMod_l4ModTriple4 m n (by omega) hn)
  have hz5 := four_mul_deficitTerm_of (γ := g5)
    (two_mul_stableDim_l4ModTriple5 m n (by omega) (by omega))
    (two_mul_deltaMod_l4ModTriple5 m n (by omega) hn)
  have hz6 := four_mul_deficitTerm_of (γ := g6)
    (two_mul_stableDim_l4ModTriple6 m n (by omega) hn)
    (two_mul_deltaMod_l4ModTriple6 m n (by omega) hn)
  have hz7 := two_mul_deficitTerm_of (γ := g7)
    (two_mul_stableDim_l4ModTriple7 m n (by omega) (by omega))
    (deltaMod_l4ModTriple7 m n (by omega) hn)
  have hz8 := two_mul_deficitTerm_of (γ := g8)
    (two_mul_stableDim_l4ModTriple8 m n (by omega) (by omega))
    (deltaMod_l4ModTriple8 m n (by omega) hn)
  have hz9 := three_mul_deficitTerm_of (γ := g9)
    (six_mul_stableDim_l4ModTriple9 m n (by omega) (by omega))
    (deltaMod_l4ModTriple9 m n (by omega) hn)
  zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 3 ≤ m by omega, show 4 ≤ m by omega,
    show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega]
    at hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9
  refine mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) ?_; push_cast
  linear_combination 3 * hz1 + 3 * hz2 + 12 * hz3 + 6 * hz4 + 3 * hz5 + 3 * hz6 + 6 * hz7 +
    6 * hz8 + 4 * hz9

/-- Verbatim numerator of printed `\eqref{DiagFormula}` (`L1571–1574`) under the `+3(...)`
sign reading at the line-break `- \cr +3(...)`. -/
def diagFormulaPaperNumPos (m n : ℤ) : ℤ :=
  6 * m ^ 5 * n + m ^ 4 * (-3 - 54 * n + 6 * n ^ 2) +
    2 * m ^ 3 * (9 + 92 * n - 39 * n ^ 2 + 10 * n ^ 3) +
    3 * (12 - 14 * n + 15 * n ^ 2 - 6 * n ^ 3 + n ^ 4) +
    3 * m ^ 2 * (-15 - 84 * n + 80 * n ^ 2 - 33 * n ^ 3 + 3 * n ^ 4) +
    m * (42 + 140 * n - 252 * n ^ 2 + 148 * n ^ 3 - 33 * n ^ 4 + 3 * n ^ 5)
/-- Definitional expansion of `diagFormulaPaperNumPos`. -/
theorem diagFormulaPaperNumPos_def (m n : ℤ) : diagFormulaPaperNumPos m n =
    6 * m ^ 5 * n + m ^ 4 * (-3 - 54 * n + 6 * n ^ 2) +
      2 * m ^ 3 * (9 + 92 * n - 39 * n ^ 2 + 10 * n ^ 3) +
      3 * (12 - 14 * n + 15 * n ^ 2 - 6 * n ^ 3 + n ^ 4) +
      3 * m ^ 2 * (-15 - 84 * n + 80 * n ^ 2 - 33 * n ^ 3 + 3 * n ^ 4) +
      m * (42 + 140 * n - 252 * n ^ 2 + 148 * n ^ 3 - 33 * n ^ 4 + 3 * n ^ 5) := by rfl

/-- Verbatim numerator of printed `\eqref{DiagFormula}` (`L1571–1574`) under the `-3(...)`
sign reading at the line-break `- \cr +3(...)`. -/
def diagFormulaPaperNumNeg (m n : ℤ) : ℤ :=
  6 * m ^ 5 * n + m ^ 4 * (-3 - 54 * n + 6 * n ^ 2) +
    2 * m ^ 3 * (9 + 92 * n - 39 * n ^ 2 + 10 * n ^ 3) -
    3 * (12 - 14 * n + 15 * n ^ 2 - 6 * n ^ 3 + n ^ 4) +
    3 * m ^ 2 * (-15 - 84 * n + 80 * n ^ 2 - 33 * n ^ 3 + 3 * n ^ 4) +
    m * (42 + 140 * n - 252 * n ^ 2 + 148 * n ^ 3 - 33 * n ^ 4 + 3 * n ^ 5)
/-- Definitional expansion of `diagFormulaPaperNumNeg`. -/
theorem diagFormulaPaperNumNeg_def (m n : ℤ) : diagFormulaPaperNumNeg m n =
    6 * m ^ 5 * n + m ^ 4 * (-3 - 54 * n + 6 * n ^ 2) +
      2 * m ^ 3 * (9 + 92 * n - 39 * n ^ 2 + 10 * n ^ 3) -
      3 * (12 - 14 * n + 15 * n ^ 2 - 6 * n ^ 3 + n ^ 4) +
      3 * m ^ 2 * (-15 - 84 * n + 80 * n ^ 2 - 33 * n ^ 3 + 3 * n ^ 4) +
      m * (42 + 140 * n - 252 * n ^ 2 + 148 * n ^ 3 - 33 * n ^ 4 + 3 * n ^ 5) := by rfl

/-- Case-1 disproof of the `+3(...)` reading of printed `\eqref{DiagFormula}` at `(5, 5)`:
`6 * Δ(5, 5; 6) = 159384 ≠ 160536`. -/
theorem diagFormula_paper_pos_ne_at_5_5 :
    6 * (deficitDelta 5 5 (5 + 5 - 4) : ℤ) ≠ diagFormulaPaperNumPos 5 5 := by
  have h := deficitDelta_l4_eq 5 5 le_rfl le_rfl
  rw [diagFormulaPaperNumPos_def]; norm_num at h ⊢; omega

/-- Case-1 disproof of the `-3(...)` reading of printed `\eqref{DiagFormula}` at `(5, 6)`:
`6 * Δ(5, 6; 7) = 329976 ≠ 326736`. -/
theorem diagFormula_paper_neg_ne_at_5_6 :
    6 * (deficitDelta 5 6 (5 + 6 - 4) : ℤ) ≠ diagFormulaPaperNumNeg 5 6 := by
  have h := deficitDelta_l4_eq 5 6 le_rfl (by omega)
  rw [diagFormulaPaperNumNeg_def]; norm_num at h ⊢; omega

/-- Check sequence for `m = 5`, `5 ≤ n ≤ 14` (`L1582`, `L1590`). -/
theorem deficitDelta_l4_m5_seq :
    (List.range' 5 10).map (fun n ↦ deficitDelta 5 n (5 + n - 4)) =
      [26564, 54996, 104624, 186488, 315336, 510224, 795116, 1199484, 1758908, 2515676] := by
  have h : (List.range' 5 10).map (fun n ↦ 6 * (deficitDelta 5 n (5 + n - 4) : ℤ)) =
      (List.range' 5 10).map (fun n : ℕ ↦
        6 * (5 : ℤ) ^ 5 * n + 5 ^ 4 * (6 * (n : ℤ) ^ 2 - 54 * n - 3) +
          2 * 5 ^ 3 * (10 * n ^ 3 - 39 * n ^ 2 + 92 * n + 9) +
          3 * 5 ^ 2 * (2 * n ^ 4 - 26 * n ^ 3 + 68 * n ^ 2 - 84 * n - 15) +
          5 * (6 * n ^ 5 - 54 * n ^ 4 + 184 * n ^ 3 - 252 * n ^ 2 + 140 * n + 42) -
          3 * (n ^ 4 - 6 * n ^ 3 + 15 * n ^ 2 - 14 * n + 12)) :=
    List.map_congr_left fun n hn ↦ deficitDelta_l4_eq 5 n le_rfl (by simp at hn; omega)
  have hz : ((List.range' 5 10).map (fun n ↦ deficitDelta 5 n (5 + n - 4))).map
      (fun x : ℕ ↦ (6 : ℤ) * x) =
      ([26564, 54996, 104624, 186488, 315336, 510224, 795116, 1199484, 1758908, 2515676] :
        List ℕ).map (fun x : ℕ ↦ (6 : ℤ) * x) := by
    rw [List.map_map]
    change (List.range' 5 10).map (fun n ↦ 6 * (deficitDelta 5 n (5 + n - 4) : ℤ)) = _
    rw [h]; decide
  exact List.map_injective_iff.mpr (fun a b hab ↦ by omega) hz

end Case533

end Papers.arxiv_2509_04234
