module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Gottlieb, Dawood Khatana, Matjaž
   Krnc, Peter Muršič, Ismael Qureshi, "Row Impartial Terminus", arXiv:2509.03390,
   https://arxiv.org/abs/2509.03390v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_03390/README.md.
-/

public import Papers.arxiv_2509_03390.Rules
public import Papers.arxiv_2509_03390.NimList

/-!
# Core–Remnant Decomposition, Odd-Row Nim Bijection, and Even-Row Mirror Response

This module formalizes Section 3 of `main.tex`
(`arXiv:2509.03390v1`), constructing `core` and `rem` on `YoungDiagram`, proving the bijective
core–remnant decomposition, proving trailing-zero invariance for `nimDigraph`, and establishing the
odd-row Nim bijection (`lem:oddtonim`) and even-row mirror response (`lem:two-move-rem`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_03390.core`, `mem_core_iff`, `rowLen_core`, `colLen_zero_core`,
  `core_le`, `core_bot`, `core_core`, `core_yd5421`: paired core of a Young diagram.
- `Papers.arxiv_2509_03390.remAtLen`, `rem`, `getD_rem`, `remAtLen_eq_rem_append_replicate`,
  `rem_bot`, `rem_eq_nil_iff`, `rem_core`, `rem_yd5421`: remnant list at length `m` and `(colLen 0
  + 1) / 2`.
- `Papers.arxiv_2509_03390.rowLen_even_eq_core_add_rem`, `rowLen_odd_eq_core`,
  `card_eq_card_core_add_sum_rem`, `eq_of_core_eq_of_rem_eq`, `IsCoreRemPair`, `ofCoreRem`,
  `coreRemEquiv`: unique core–remnant reconstruction.
- `Papers.arxiv_2509_03390.nimDigraph_grundy_append_zero`,
  `nimDigraph_misereGrundy_append_zero`, `nimDigraph_conwayPair_append_zero`,
  `nimDigraph_grundy_remAtLen`, `nimDigraph_misereGrundy_remAtLen`,
  `nimDigraph_conwayPair_remAtLen`: trailing-zero invariance for `nimDigraph`.
- `Papers.arxiv_2509_03390.core_eq_of_ritOddMove`, `remAtLen_adj_of_ritOddMove`,
  `rem_adj_of_ritOddMove`, `exists_unique_ritOddMove_of_nim_adj`, `remOddEquiv`: odd-row `RIT` to
  `nimDigraph` move bijection.
- `Papers.arxiv_2509_03390.two_le_colLen_of_ritEvenMove`, `ritMirrorOdd`,
  `ritRowMove_ritMirrorOdd`, `remAtLen_ritMirrorOdd`,
  `exists_ritOddMove_remAtLen_eq_of_ritEvenMove`, `exists_ritOddMove_rem_eq_of_ritEvenMove`,
  `exists_ritOddMove_rem_eq_or_of_ritEvenMove`,
  `exists_ritOddMove_conwayPair_rem_eq_of_ritEvenMove`: mirror odd-row response to even-row moves.

## Source correspondence

- `main.tex` (`arXiv:2509.03390v1`), Section 3 (`sec:3`):
  - Core and remnant (lines 278–281): `core`, `remAtLen`, `rem`, `IsCoreRemPair`, `ofCoreRem`,
    `coreRemEquiv`.
  - `lem:oddtonim`: `core_eq_of_ritOddMove`, `remAtLen_adj_of_ritOddMove`,
    `rem_adj_of_ritOddMove`, `exists_unique_ritOddMove_of_nim_adj`, `remOddEquiv`.
  - `lem:two-move-rem`: `two_le_colLen_of_ritEvenMove`, `ritMirrorOdd`,
    `ritRowMove_ritMirrorOdd`, `remAtLen_ritMirrorOdd`,
    `exists_ritOddMove_remAtLen_eq_of_ritEvenMove`, `exists_ritOddMove_rem_eq_of_ritEvenMove`,
    `exists_ritOddMove_rem_eq_or_of_ritEvenMove`,
    `exists_ritOddMove_conwayPair_rem_eq_of_ritEvenMove`.

## Formalization Notes

- Trailing-zero length discrepancy in `lem:oddtonim` and `lem:two-move-rem` (`arXiv:2509.03390v1`):
  because `rem lam` truncates trailing zeros past `(lam.colLen 0 + 1) / 2` while `nimDigraph`
  preserves list length: (1) emptying the last row of an odd-row diagram (e.g. `ofRows ![1]` to
  `⊥`) makes `rem μ` one entry shorter than `rem lam`, so `remAtLen ((lam.colLen 0 + 1) / 2) μ =
  rem μ ++ [0]` rather than `rem μ` is a `nimDigraph` option of `rem lam`; and (2) in
  `lem:two-move-rem`, reducing a terminal equal-length even row to `0` (e.g. `ofRows ![1, 1]` to
  `ofRows ![1]`, mirrored to `⊥`) yields `rem ν ++ [0] = rem lam` instead of `rem ν = rem lam`.
  Trailing-zero invariance of `nimDigraph` preserves `grundy`, `misereGrundy`, and `conwayPair`.
-/

public section

namespace Papers.arxiv_2509_03390

open Function

/-! ### 1. Core and remnant definitions and basic API -/

section CoreAndRem

/-- The `core` of a Young diagram `lam`: each even row `2 * m` is trimmed down to the length of
row `2 * m + 1`, so `(i, j) ∈ core lam` iff `(2 * (i / 2) + 1, j) ∈ lam`. -/
def core (lam : YoungDiagram) : YoungDiagram where
  cells := lam.cells.filter fun p ↦ (2 * (p.1 / 2) + 1, p.2) ∈ lam
  isLowerSet := by
    rintro ⟨a₂, b₂⟩ ⟨a₁, b₁⟩ ⟨ha, hb⟩ hmem
    simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hmem ⊢
    refine ⟨lam.up_left_mem ha hb hmem.1, lam.up_left_mem ?_ hb hmem.2⟩
    have hdiv : a₁ / 2 ≤ a₂ / 2 := Nat.div_le_div_right ha
    omega

/-- Definitional cell-set formula for `core`. -/
lemma core_def (lam : YoungDiagram) :
    (core lam).cells = lam.cells.filter fun p ↦ (2 * (p.1 / 2) + 1, p.2) ∈ lam := by rfl

/-- Membership in `core lam`: `(i, j) ∈ core lam` iff `(2 * (i / 2) + 1, j) ∈ lam`. -/
@[simp]
theorem mem_core_iff {lam : YoungDiagram} {p : ℕ × ℕ} :
    p ∈ core lam ↔ (2 * (p.1 / 2) + 1, p.2) ∈ lam := by
  rw [← YoungDiagram.mem_cells, core_def, Finset.mem_filter, YoungDiagram.mem_cells]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lam.up_left_mem (by omega) le_rfl h, h⟩⟩

/-- Row `i` of `core lam` has length `lam.rowLen (2 * (i / 2) + 1)`. -/
@[simp]
theorem rowLen_core (lam : YoungDiagram) (i : ℕ) :
    (core lam).rowLen i = lam.rowLen (2 * (i / 2) + 1) := by
  refine le_antisymm ?_ (YoungDiagram.le_rowLen_of_forall_mem fun j hj ↦ by
    rwa [mem_core_iff, lam.mem_iff_lt_rowLen])
  by_contra hgt
  have hmem := (core lam).mem_iff_lt_rowLen.mpr (Nat.lt_of_not_le hgt)
  rw [mem_core_iff, lam.mem_iff_lt_rowLen] at hmem
  exact Nat.lt_irrefl _ hmem

/-- Even-indexed rows `2 * m` of `core lam` have length `lam.rowLen (2 * m + 1)`. -/
theorem rowLen_core_even (lam : YoungDiagram) (m : ℕ) :
    (core lam).rowLen (2 * m) = lam.rowLen (2 * m + 1) := by
  rw [rowLen_core]; congr 1; omega

/-- Odd-indexed rows `2 * m + 1` of `core lam` have length `lam.rowLen (2 * m + 1)`. -/
theorem rowLen_core_odd (lam : YoungDiagram) (m : ℕ) :
    (core lam).rowLen (2 * m + 1) = lam.rowLen (2 * m + 1) := by
  rw [rowLen_core]; congr 1; omega

/-- Paired rows of `core lam` have equal lengths. -/
theorem rowLen_core_even_eq_odd (lam : YoungDiagram) (m : ℕ) :
    (core lam).rowLen (2 * m) = (core lam).rowLen (2 * m + 1) := by
  rw [rowLen_core_even, rowLen_core_odd]

private lemma lt_colLen_zero_of_rowLen_pos {lam : YoungDiagram} {i : ℕ}
    (h : 0 < lam.rowLen i) : i < lam.colLen 0 :=
  (lam.mem_iff_lt_colLen (i := i) (j := 0)).mp (lam.mem_iff_lt_rowLen.mpr h)

private lemma rowLen_pos_of_lt_colLen_zero {lam : YoungDiagram} {i : ℕ}
    (h : i < lam.colLen 0) : 0 < lam.rowLen i :=
  lam.mem_iff_lt_rowLen.mp ((lam.mem_iff_lt_colLen (i := i) (j := 0)).mpr h)

/-- The number of nonempty rows of `core lam` is `2 * (lam.colLen 0 / 2)`. -/
@[simp]
theorem colLen_zero_core (lam : YoungDiagram) :
    (core lam).colLen 0 = 2 * (lam.colLen 0 / 2) := by
  refine le_antisymm ?_ ?_
  · rw [colLen_zero_le_iff_rowLen_eq_zero, rowLen_core]
    exact YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
  · by_cases hk : lam.colLen 0 / 2 = 0
    · simp [hk]
    · have hpos : 0 < (core lam).rowLen (2 * (lam.colLen 0 / 2) - 1) := by
        rw [rowLen_core, show 2 * ((2 * (lam.colLen 0 / 2) - 1) / 2) + 1 =
            2 * (lam.colLen 0 / 2) - 1 by omega]
        exact rowLen_pos_of_lt_colLen_zero (by omega)
      have := lt_colLen_zero_of_rowLen_pos hpos; omega

/-- The core of `lam` is contained in `lam`. -/
theorem core_le (lam : YoungDiagram) : core lam ≤ lam :=
  YoungDiagram.le_of_forall_rowLen_le fun i ↦ by
    rw [rowLen_core]; exact lam.rowLen_anti i (2 * (i / 2) + 1) (by omega)

/-- The core of `⊥` is `⊥`. -/
@[simp]
theorem core_bot : core ⊥ = ⊥ := le_bot_iff.mp (core_le ⊥)

/-- Taking the core is idempotent. -/
@[simp]
theorem core_core (lam : YoungDiagram) : core (core lam) = core lam :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by
    rw [rowLen_core, rowLen_core, rowLen_core]; congr 1; omega)

/-- The length-`m` remnant list of `lam`: entry `i < m` is `lam.rowLen (2 * i) - lam.rowLen
(2 * i + 1)`. -/
def remAtLen (m : ℕ) (lam : YoungDiagram) : List ℕ :=
  List.ofFn fun i : Fin m ↦ lam.rowLen (2 * i.1) - lam.rowLen (2 * i.1 + 1)

/-- Definitional unfolding of `remAtLen`. -/
lemma remAtLen_def (m : ℕ) (lam : YoungDiagram) :
    remAtLen m lam =
      List.ofFn fun i : Fin m ↦ lam.rowLen (2 * i.1) - lam.rowLen (2 * i.1 + 1) := by rfl

/-- The canonical remnant list `rem lam`, of length `(lam.colLen 0 + 1) / 2`. -/
def rem (lam : YoungDiagram) : List ℕ := remAtLen ((lam.colLen 0 + 1) / 2) lam

/-- Definitional unfolding of `rem`. -/
lemma rem_def (lam : YoungDiagram) : rem lam = remAtLen ((lam.colLen 0 + 1) / 2) lam := by rfl

/-- Length of `remAtLen m lam`. -/
@[simp]
theorem length_remAtLen (m : ℕ) (lam : YoungDiagram) : (remAtLen m lam).length = m := by
  rw [remAtLen_def, List.length_ofFn]

/-- Length of `rem lam`. -/
@[simp]
theorem length_rem (lam : YoungDiagram) : (rem lam).length = (lam.colLen 0 + 1) / 2 := by
  rw [rem_def, length_remAtLen]

/-- `i`-th entry of `remAtLen m lam`. -/
@[simp]
theorem getElem_remAtLen (m : ℕ) (lam : YoungDiagram) (i : ℕ)
    (hi : i < (remAtLen m lam).length) :
    (remAtLen m lam)[i] = lam.rowLen (2 * i) - lam.rowLen (2 * i + 1) := by
  simp only [remAtLen_def, List.getElem_ofFn]

/-- `i`-th entry of `rem lam`. -/
@[simp]
theorem getElem_rem (lam : YoungDiagram) (i : ℕ) (hi : i < (rem lam).length) :
    (rem lam)[i] = lam.rowLen (2 * i) - lam.rowLen (2 * i + 1) := by
  simp only [rem_def, getElem_remAtLen]

/-- Safe default-`0` indexing into `rem lam`. -/
theorem getD_rem (lam : YoungDiagram) (i : ℕ) :
    (rem lam).getD i 0 = lam.rowLen (2 * i) - lam.rowLen (2 * i + 1) := by
  by_cases hi : i < (rem lam).length
  · rw [List.getD_eq_getElem _ _ hi, getElem_rem]
  · have hlen : (lam.colLen 0 + 1) / 2 ≤ i := by rw [length_rem] at hi; exact Nat.le_of_not_lt hi
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega), Nat.zero_sub]

/-- Padding `rem lam` with trailing zeros reproduces `remAtLen m lam` when
`(lam.colLen 0 + 1) / 2 ≤ m`. -/
theorem remAtLen_eq_rem_append_replicate {m : ℕ} {lam : YoungDiagram}
    (hm : (lam.colLen 0 + 1) / 2 ≤ m) :
    remAtLen m lam = rem lam ++ List.replicate (m - (lam.colLen 0 + 1) / 2) 0 := by
  refine List.ext_getElem (by simp [hm]) fun i hi₁ hi₂ ↦ ?_
  rw [length_remAtLen] at hi₁; rw [getElem_remAtLen]
  by_cases hi : i < (rem lam).length
  · rw [List.getElem_append_left hi, getElem_rem]
  · have hle : (lam.colLen 0 + 1) / 2 ≤ i := by rw [length_rem] at hi; exact Nat.le_of_not_lt hi
    rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_replicate,
      YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega), Nat.zero_sub]

/-- The remnant of `⊥` is `[]`. -/
@[simp]
theorem rem_bot : rem ⊥ = [] := by
  rw [List.eq_nil_iff_length_eq_zero, length_rem, YoungDiagram.colLen_bot]

/-- A Young diagram has empty remnant iff it is `⊥`. -/
theorem rem_eq_nil_iff {lam : YoungDiagram} : rem lam = [] ↔ lam = ⊥ := by
  rw [List.eq_nil_iff_length_eq_zero, length_rem, eq_bot_iff_rowLen_zero,
    ← colLen_zero_le_iff_rowLen_eq_zero]; omega

/-- The remnant of `core lam` consists of `lam.colLen 0 / 2` zeros. -/
@[simp]
theorem rem_core (lam : YoungDiagram) :
    rem (core lam) = List.replicate (lam.colLen 0 / 2) 0 := by
  refine List.ext_getElem (by rw [length_rem, colLen_zero_core, List.length_replicate]; omega)
    fun i hi₁ hi₂ ↦ ?_
  rw [getElem_rem, rowLen_core_even, rowLen_core_odd, Nat.sub_self, List.getElem_replicate]

private lemma yd5421_eq : yd5421 = ofRows ![5, 4, 2, 1] := rfl

/-- Explicit remnant of `(5, 4, 2, 1)`: `[1, 1]`. -/
@[simp]
theorem rem_yd5421 : rem yd5421 = [1, 1] := by
  have hcol : yd5421.colLen 0 = 4 := by
    rw [yd5421_eq, colLen_zero_ofRows_eq_of_pos _ _ (fun i ↦ by fin_cases i <;> decide)]
  refine List.ext_getElem (by simp [hcol]) fun i hi₁ hi₂ ↦ ?_
  rw [length_rem, hcol] at hi₁; interval_cases i <;> simp [yd5421_eq]

/-- Explicit core of `(5, 4, 2, 1)`: `(4, 4, 1, 1)`. -/
theorem core_yd5421 : core yd5421 = ofRows ![4, 4, 1, 1] := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_core, yd5421_eq, rowLen_ofRows, rowLen_ofRows]
  rcases lt_or_ge i 4 with hi | hi
  · interval_cases i <;> decide
  · rw [dite_eq_right (by omega), dite_eq_right (Nat.not_lt_of_ge hi)]

end CoreAndRem

/-! ### 2. Unique core–remnant decomposition -/

section CoreRemDecomposition

/-- Every even-indexed row length decomposes as `(core lam).rowLen (2 * m) + (rem lam).getD m 0`. -/
theorem rowLen_even_eq_core_add_rem (lam : YoungDiagram) (m : ℕ) :
    lam.rowLen (2 * m) = (core lam).rowLen (2 * m) + (rem lam).getD m 0 := by
  rw [rowLen_core_even, getD_rem]
  have hle := lam.rowLen_anti (2 * m) (2 * m + 1) (Nat.le_succ _)
  omega

/-- Every odd-indexed row length is preserved in `core lam`. -/
theorem rowLen_odd_eq_core (lam : YoungDiagram) (m : ℕ) :
    lam.rowLen (2 * m + 1) = (core lam).rowLen (2 * m + 1) :=
  (rowLen_core_odd lam m).symm

private lemma sum_two_mul_range (f : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), f i = ∑ m ∈ Finset.range k, (f (2 * m) + f (2 * m + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]; omega

/-- Box-counting decomposition: `lam.card = (core lam).card + (rem lam).sum`. -/
theorem card_eq_card_core_add_sum_rem (lam : YoungDiagram) :
    lam.card = (core lam).card + (rem lam).sum := by
  let k := (lam.colLen 0 + 1) / 2
  have hsum_lam : lam.card =
      ∑ m ∈ Finset.range k, (lam.rowLen (2 * m) + lam.rowLen (2 * m + 1)) := by
    rw [YoungDiagram.card_eq_sum_range_rowLen lam (N := 2 * k) (by omega), sum_two_mul_range]
  have hsum_core : (core lam).card =
      ∑ m ∈ Finset.range k, ((core lam).rowLen (2 * m) + (core lam).rowLen (2 * m + 1)) := by
    rw [YoungDiagram.card_eq_sum_range_rowLen (core lam) (N := 2 * k)
        (by rw [colLen_zero_core]; omega), sum_two_mul_range]
  have hsum_rem : (rem lam).sum =
      ∑ m ∈ Finset.range k, (lam.rowLen (2 * m) - lam.rowLen (2 * m + 1)) := by
    rw [rem_def, remAtLen_def, List.sum_ofFn,
      Fin.sum_univ_eq_sum_range (fun m ↦ lam.rowLen (2 * m) - lam.rowLen (2 * m + 1)) k]
  rw [hsum_lam, hsum_core, hsum_rem, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [rowLen_core_even, rowLen_core_odd]
  have := lam.rowLen_anti (2 * m) (2 * m + 1) (Nat.le_succ _); omega

/-- A Young diagram is uniquely determined by its `core` and `rem`. -/
theorem eq_of_core_eq_of_rem_eq {lam μ : YoungDiagram} (hc : core lam = core μ)
    (hr : rem lam = rem μ) : lam = μ := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · rw [rowLen_even_eq_core_add_rem lam, rowLen_even_eq_core_add_rem μ, hc, hr]
  · rw [rowLen_odd_eq_core lam, rowLen_odd_eq_core μ, hc]

/-- Characterization of valid core–remnant pairs `(c, r)`. -/
def IsCoreRemPair (c : YoungDiagram) (r : List ℕ) : Prop :=
  (∀ m : ℕ, c.rowLen (2 * m) = c.rowLen (2 * m + 1)) ∧
    (r.length = c.colLen 0 / 2 ∨ (r.length = c.colLen 0 / 2 + 1 ∧
      ∃ h : c.colLen 0 / 2 < r.length, 0 < r[c.colLen 0 / 2]'h)) ∧
    (∀ i : Fin r.length, 0 < i.1 → c.rowLen (2 * i.1 + 1) + r[i] ≤ c.rowLen (2 * i.1 - 1))

/-- Definitional unfolding of `IsCoreRemPair`. -/
lemma isCoreRemPair_def (c : YoungDiagram) (r : List ℕ) :
    IsCoreRemPair c r = ((∀ m : ℕ, c.rowLen (2 * m) = c.rowLen (2 * m + 1)) ∧
      (r.length = c.colLen 0 / 2 ∨ (r.length = c.colLen 0 / 2 + 1 ∧
        ∃ h : c.colLen 0 / 2 < r.length, 0 < r[c.colLen 0 / 2]'h)) ∧
      (∀ i : Fin r.length, 0 < i.1 →
        c.rowLen (2 * i.1 + 1) + r[i] ≤ c.rowLen (2 * i.1 - 1))) := by rfl

/-- Characterization of `IsCoreRemPair`. -/
@[simp, grind =]
theorem isCoreRemPair_iff {c : YoungDiagram} {r : List ℕ} :
    IsCoreRemPair c r ↔ (∀ m : ℕ, c.rowLen (2 * m) = c.rowLen (2 * m + 1)) ∧
      (r.length = c.colLen 0 / 2 ∨ (r.length = c.colLen 0 / 2 + 1 ∧
        ∃ h : c.colLen 0 / 2 < r.length, 0 < r[c.colLen 0 / 2]'h)) ∧
      (∀ i : Fin r.length, 0 < i.1 →
        c.rowLen (2 * i.1 + 1) + r[i] ≤ c.rowLen (2 * i.1 - 1)) := .rfl

private lemma even_colLen_zero_of_paired {c : YoungDiagram}
    (hc : ∀ m : ℕ, c.rowLen (2 * m) = c.rowLen (2 * m + 1)) :
    2 * (c.colLen 0 / 2) = c.colLen 0 := by
  by_contra hne
  have hpos := rowLen_pos_of_lt_colLen_zero (lam := c) (i := 2 * (c.colLen 0 / 2)) (by omega)
  have hzero : c.rowLen (2 * (c.colLen 0 / 2) + 1) = 0 :=
    YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
  have := hc (c.colLen 0 / 2); omega

private lemma antitone_of_succ_le {n : ℕ} {f : Fin n → ℕ}
    (hf : ∀ (i : ℕ) (hi : i + 1 < n), f ⟨i + 1, hi⟩ ≤ f ⟨i, by omega⟩) : Antitone f := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
  induction d generalizing b with
  | zero => obtain rfl : a = b := Fin.ext (by omega); exact le_rfl
  | succ d ih =>
    have hstep := hf (a.1 + d) (by omega)
    have hprev := ih (b := ⟨a.1 + d, by omega⟩) (Fin.le_def.mpr (by simp)) rfl
    rw [show (⟨a.1 + d + 1, by omega⟩ : Fin n) = b from Fin.ext (by dsimp; omega)] at hstep
    exact hstep.trans hprev

private def coreRemRowFun (c : YoungDiagram) (r : List ℕ) : Fin (2 * r.length) → ℕ :=
  fun j ↦ if hj : j.1 % 2 = 0 then c.rowLen (j.1 + 1) + r[j.1 / 2]'(by omega) else c.rowLen j.1

private lemma antitone_coreRemRowFun {c : YoungDiagram} {r : List ℕ} (h : IsCoreRemPair c r) :
    Antitone (coreRemRowFun c r) := by
  refine antitone_of_succ_le fun i hi ↦ ?_
  dsimp only [coreRemRowFun]
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · have h0 : (2 * m) % 2 = 0 := by omega
    have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
    rw [dite_eq_left h0, dite_eq_right h1]; exact Nat.le_add_right _ _
  · have h0 : (2 * m + 1) % 2 ≠ 0 := by omega
    have h1 : (2 * m + 1 + 1) % 2 = 0 := by omega
    rw [dite_eq_right h0, dite_eq_left h1]
    have hstep := h.2.2 ⟨m + 1, by omega⟩ (Nat.succ_pos m)
    have hrw2 : 2 * m + 1 = 2 * (m + 1) - 1 := by omega
    simp only [show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 by omega]
    rw [← hrw2] at hstep; simpa using hstep

/-- Reconstruct a `YoungDiagram` from a valid core–remnant pair `(c, r)`. -/
def ofCoreRem (c : YoungDiagram) (r : List ℕ) (h : IsCoreRemPair c r) : YoungDiagram :=
  ofRows (coreRemRowFun c r) (antitone_coreRemRowFun h)

/-- Even-indexed row length of `ofCoreRem c r h`. -/
theorem rowLen_ofCoreRem_even (c : YoungDiagram) (r : List ℕ) (h : IsCoreRemPair c r) (m : ℕ) :
    (ofCoreRem c r h).rowLen (2 * m) =
      if hm : m < r.length then c.rowLen (2 * m + 1) + r[m] else 0 := by
  rw [ofCoreRem, rowLen_ofRows]; by_cases hm : m < r.length
  · rw [dite_eq_left hm, dite_eq_left (by omega)]; simp [coreRemRowFun]
  · rw [dite_eq_right hm, dite_eq_right (by omega)]

/-- Odd-indexed row length of `ofCoreRem c r h`. -/
theorem rowLen_ofCoreRem_odd (c : YoungDiagram) (r : List ℕ) (h : IsCoreRemPair c r) (m : ℕ) :
    (ofCoreRem c r h).rowLen (2 * m + 1) = c.rowLen (2 * m + 1) := by
  rw [ofCoreRem, rowLen_ofRows]; by_cases hm : m < r.length
  · rw [dite_eq_left (by omega)]; dsimp only [coreRemRowFun]; rw [dite_eq_right (by omega)]
  · rw [dite_eq_right (by omega)]
    have := even_colLen_zero_of_paired h.1
    have : c.colLen 0 / 2 ≤ r.length := by rcases h.2.1 with heq | ⟨heq, _⟩ <;> omega
    exact (YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)).symm

/-- Every `lam : YoungDiagram` gives rise to a valid core–remnant pair `(core lam, rem lam)`. -/
theorem isCoreRemPair_core_rem (lam : YoungDiagram) : IsCoreRemPair (core lam) (rem lam) := by
  refine ⟨fun m ↦ rowLen_core_even_eq_odd lam m, ?_, ?_⟩
  · rcases Nat.even_or_odd' (lam.colLen 0) with ⟨k, hk | hk⟩
    · left; rw [length_rem, colLen_zero_core, hk]; omega
    · right
      have hlt : (core lam).colLen 0 / 2 < (rem lam).length := by
        rw [length_rem, colLen_zero_core, hk]; omega
      refine ⟨by rw [length_rem, colLen_zero_core, hk]; omega, hlt, ?_⟩
      have hdiv : (core lam).colLen 0 / 2 = k := by rw [colLen_zero_core, hk]; omega
      have hpos := rowLen_pos_of_lt_colLen_zero (lam := lam) (i := 2 * k) (by omega)
      have hzero : lam.rowLen (2 * k + 1) = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
      simp only [getElem_rem, hdiv, hzero, Nat.sub_zero]; exact hpos
  · intro i hi
    change (core lam).rowLen (2 * i.1 + 1) + (rem lam)[i.1] ≤ (core lam).rowLen (2 * i.1 - 1)
    rw [getElem_rem, rowLen_core, rowLen_core,
      show 2 * ((2 * i.1 + 1) / 2) + 1 = 2 * i.1 + 1 by omega,
      show 2 * ((2 * i.1 - 1) / 2) + 1 = 2 * i.1 - 1 by omega]
    have := lam.rowLen_anti (2 * i.1) (2 * i.1 + 1) (by omega)
    have := lam.rowLen_anti (2 * i.1 - 1) (2 * i.1) (by omega); omega

/-- The core of `ofCoreRem c r h` recovers `c`. -/
@[simp]
theorem core_ofCoreRem (c : YoungDiagram) (r : List ℕ) (h : IsCoreRemPair c r) :
    core (ofCoreRem c r h) = c := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_core, rowLen_ofCoreRem_odd]; rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · rw [show 2 * (2 * m / 2) + 1 = 2 * m + 1 by omega, h.1 m]
  · rw [show 2 * ((2 * m + 1) / 2) + 1 = 2 * m + 1 by omega]

/-- The remnant of `ofCoreRem c r h` recovers `r`. -/
@[simp]
theorem rem_ofCoreRem (c : YoungDiagram) (r : List ℕ) (h : IsCoreRemPair c r) :
    rem (ofCoreRem c r h) = r := by
  have hcol_even := even_colLen_zero_of_paired h.1
  have hlen : ((ofCoreRem c r h).colLen 0 + 1) / 2 = r.length := by
    have hle : (ofCoreRem c r h).colLen 0 ≤ 2 * r.length := by
      rw [ofCoreRem]; exact colLen_zero_ofRows_le _ _
    rcases h.2.1 with heq | ⟨heq, hlt, hpos⟩
    · rcases Nat.eq_zero_or_pos r.length with hr0 | hrpos
      · omega
      · have hpos_lam : 0 < (ofCoreRem c r h).rowLen (2 * (r.length - 1) + 1) := by
          rw [rowLen_ofCoreRem_odd]; exact rowLen_pos_of_lt_colLen_zero (lam := c) (by omega)
        have := lt_colLen_zero_of_rowLen_pos hpos_lam; omega
    · have hpos_lam : 0 < (ofCoreRem c r h).rowLen (2 * (c.colLen 0 / 2)) := by
        rw [rowLen_ofCoreRem_even, dite_eq_left hlt]; omega
      have hzero_lam : (ofCoreRem c r h).rowLen (2 * (c.colLen 0 / 2) + 1) = 0 := by
        rw [rowLen_ofCoreRem_odd]; exact YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
      have := lt_colLen_zero_of_rowLen_pos hpos_lam
      have := colLen_zero_le_iff_rowLen_eq_zero.mpr hzero_lam; omega
  refine List.ext_getElem (by rw [length_rem, hlen]) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_rem, rowLen_ofCoreRem_even, rowLen_ofCoreRem_odd, dite_eq_left hi₂]; omega

/-- Reconstructing from `(core lam, rem lam)` recovers `lam`. -/
@[simp]
theorem ofCoreRem_core_rem (lam : YoungDiagram) :
    ofCoreRem (core lam) (rem lam) (isCoreRemPair_core_rem lam) = lam :=
  eq_of_core_eq_of_rem_eq (core_ofCoreRem _ _ _) (rem_ofCoreRem _ _ _)

/-- Explicit bijection between `YoungDiagram` and valid core–remnant pairs. -/
def coreRemEquiv : YoungDiagram ≃ {x : YoungDiagram × List ℕ // IsCoreRemPair x.1 x.2} where
  toFun lam := ⟨(core lam, rem lam), isCoreRemPair_core_rem lam⟩
  invFun x := ofCoreRem x.1.1 x.1.2 x.2
  left_inv := ofCoreRem_core_rem
  right_inv x := Subtype.ext (Prod.ext (core_ofCoreRem x.1.1 x.1.2 x.2)
    (rem_ofCoreRem x.1.1 x.1.2 x.2))

/-- Forward evaluation of `coreRemEquiv`. -/
@[simp]
theorem coreRemEquiv_apply (lam : YoungDiagram) :
    (coreRemEquiv lam).1 = (core lam, rem lam) := by rfl

/-- Inverse evaluation of `coreRemEquiv`. -/
@[simp]
theorem coreRemEquiv_symm_apply (x : {x : YoungDiagram × List ℕ // IsCoreRemPair x.1 x.2}) :
    coreRemEquiv.symm x = ofCoreRem x.1.1 x.1.2 x.2 := by rfl

end CoreRemDecomposition

/-! ### 3. Trailing-zero invariance for `nimDigraph` -/

section TrailingZeroInvariance

private lemma foldr_xor_append_zero (p : List ℕ) :
    (p ++ [0]).foldr (· ^^^ ·) 0 = p.foldr (· ^^^ ·) 0 := by
  rw [List.foldr_append, List.foldr_cons, List.foldr_nil, Nat.xor_zero]

/-- Appending a zero heap preserves the normal Grundy value in `nimDigraph`. -/
theorem nimDigraph_grundy_append_zero (p : List ℕ) :
    nimDigraph.grundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite (p ++ [0]) =
      nimDigraph.grundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite p := by
  rw [nimDigraph_grundy, nimDigraph_grundy, foldr_xor_append_zero]

/-- Appending a zero heap preserves the Conway pair in `nimDigraph`. -/
@[simp]
theorem nimDigraph_conwayPair_append_zero (p : List ℕ) :
    nimDigraph.conwayPair nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite (p ++ [0]) =
      nimDigraph.conwayPair nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite p := by
  rw [nimDigraph_conwayPair, nimDigraph_conwayPair]
  have htwo : (∃ x ∈ p ++ [0], 2 ≤ x) ↔ ∃ x ∈ p, 2 ≤ x := by
    simp only [List.mem_append, List.mem_singleton]
    exact ⟨fun ⟨x, hx, hx2⟩ ↦ ⟨x, hx.elim id (fun h ↦ by omega), hx2⟩,
      fun ⟨x, hx, hx2⟩ ↦ ⟨x, .inl hx, hx2⟩⟩
  have hcnt : (p ++ [0]).count 1 = p.count 1 := by
    rw [List.count_append, List.count_cons, beq_false_of_ne (by decide), List.count_nil]; simp
  simp only [htwo, foldr_xor_append_zero, hcnt]

/-- Appending a zero heap preserves the misère Grundy value in `nimDigraph`. -/
@[simp]
theorem nimDigraph_misereGrundy_append_zero (p : List ℕ) :
    nimDigraph.misereGrundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite (p ++ [0]) =
      nimDigraph.misereGrundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite p := by
  simpa only [Digraph.conwayPair_def] using congrArg Prod.snd (nimDigraph_conwayPair_append_zero p)

/-- Appending `k` zero heaps preserves the normal Grundy value in `nimDigraph`. -/
theorem nimDigraph_grundy_append_replicate_zero (p : List ℕ) (k : ℕ) :
    nimDigraph.grundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite
        (p ++ List.replicate k 0) =
      nimDigraph.grundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite p := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ', ← List.append_assoc, nimDigraph_grundy_append_zero, ih]

/-- Appending `k` zero heaps preserves the misère Grundy value in `nimDigraph`. -/
@[simp]
theorem nimDigraph_misereGrundy_append_replicate_zero (p : List ℕ) (k : ℕ) :
    nimDigraph.misereGrundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite
        (p ++ List.replicate k 0) =
      nimDigraph.misereGrundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, nimDigraph_misereGrundy_append_zero, ih]

/-- Appending `k` zero heaps preserves the Conway pair in `nimDigraph`. -/
@[simp]
theorem nimDigraph_conwayPair_append_replicate_zero (p : List ℕ) (k : ℕ) :
    nimDigraph.conwayPair nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite
        (p ++ List.replicate k 0) =
      nimDigraph.conwayPair nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, nimDigraph_conwayPair_append_zero, ih]

/-- For `(lam.colLen 0 + 1) / 2 ≤ m`, `remAtLen m lam` has the same normal Grundy value as
`rem lam`. -/
theorem nimDigraph_grundy_remAtLen {m : ℕ} {lam : YoungDiagram}
    (hm : (lam.colLen 0 + 1) / 2 ≤ m) :
    nimDigraph.grundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite (remAtLen m lam) =
      nimDigraph.grundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite (rem lam) := by
  rw [remAtLen_eq_rem_append_replicate hm, nimDigraph_grundy_append_replicate_zero]

/-- For `(lam.colLen 0 + 1) / 2 ≤ m`, `remAtLen m lam` has the same misère Grundy value as
`rem lam`. -/
theorem nimDigraph_misereGrundy_remAtLen {m : ℕ} {lam : YoungDiagram}
    (hm : (lam.colLen 0 + 1) / 2 ≤ m) :
    nimDigraph.misereGrundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite
        (remAtLen m lam) =
      nimDigraph.misereGrundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite
        (rem lam) := by
  rw [remAtLen_eq_rem_append_replicate hm, nimDigraph_misereGrundy_append_replicate_zero]

/-- For `(lam.colLen 0 + 1) / 2 ≤ m`, `remAtLen m lam` has the same Conway pair as `rem lam`. -/
theorem nimDigraph_conwayPair_remAtLen {m : ℕ} {lam : YoungDiagram}
    (hm : (lam.colLen 0 + 1) / 2 ≤ m) :
    nimDigraph.conwayPair nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite
        (remAtLen m lam) =
      nimDigraph.conwayPair nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite
        (rem lam) := by
  rw [remAtLen_eq_rem_append_replicate hm, nimDigraph_conwayPair_append_replicate_zero]

end TrailingZeroInvariance

/-! ### 4. Odd-row RIT moves and the Nim bijection -/

section OddToNim

/-- Every odd-row `RIT` move leaves `core` invariant. -/
theorem core_eq_of_ritOddMove {lam μ : YoungDiagram} (h : ritOddMove lam μ) :
    core μ = core lam := by
  obtain ⟨m, hm⟩ := ritOddMove_iff.mp h
  obtain ⟨c, _, _, hrow⟩ := ritRowMove_iff.mp hm
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_core, rowLen_core, hrow (2 * (i / 2) + 1), ite_eq_right (by omega)]

private lemma le_of_ritRowMove {i : ℕ} {lam μ : YoungDiagram} (h : ritRowMove i lam μ) :
    μ ≤ lam := by
  obtain ⟨c, _, hhi, hrow⟩ := ritRowMove_iff.mp h
  refine YoungDiagram.le_of_forall_rowLen_le fun j ↦ ?_
  rw [hrow j]; split_ifs with hj
  · subst hj; exact hhi.le
  · exact le_rfl

private lemma eq_of_core_eq_of_remAtLen_eq {N : ℕ} {μ₁ μ₂ : YoungDiagram}
    (hcol₁ : μ₁.colLen 0 ≤ 2 * N) (hcol₂ : μ₂.colLen 0 ≤ 2 * N)
    (hc : core μ₁ = core μ₂) (hr : remAtLen N μ₁ = remAtLen N μ₂) : μ₁ = μ₂ := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · by_cases hm : m < N
    · have hget := congrArg (fun l : List ℕ ↦ l[m]?) hr
      rw [List.getElem?_eq_getElem (by simpa using hm),
        List.getElem?_eq_getElem (by simpa using hm), Option.some.injEq,
        getElem_remAtLen, getElem_remAtLen] at hget
      have hodd : μ₁.rowLen (2 * m + 1) = μ₂.rowLen (2 * m + 1) := by
        rw [rowLen_odd_eq_core μ₁, rowLen_odd_eq_core μ₂, hc]
      have hle₁ := μ₁.rowLen_anti (2 * m) (2 * m + 1) (Nat.le_succ _)
      have hle₂ := μ₂.rowLen_anti (2 * m) (2 * m + 1) (Nat.le_succ _)
      omega
    · have h2m : 2 * N ≤ 2 * m := by omega
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol₁.trans h2m),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol₂.trans h2m)]
  · rw [rowLen_odd_eq_core μ₁, rowLen_odd_eq_core μ₂, hc]

/-- An odd-row `RIT` move `ritOddMove lam μ` induces a `nimDigraph` move from `rem lam` to
`remAtLen ((lam.colLen 0 + 1) / 2) μ`. -/
theorem remAtLen_adj_of_ritOddMove {lam μ : YoungDiagram} (h : ritOddMove lam μ) :
    nimDigraph.Adj (rem lam) (remAtLen ((lam.colLen 0 + 1) / 2) μ) := by
  obtain ⟨m, hm⟩ := ritOddMove_iff.mp h
  obtain ⟨c, hlo, hhi, hrow⟩ := ritRowMove_iff.mp hm
  have hcol : 2 * m < lam.colLen 0 := lt_colLen_zero_of_rowLen_pos (by omega)
  have hm_lt : m < (rem lam).length := by rw [length_rem]; omega
  refine nimDigraph_adj_iff.mpr ⟨⟨m, hm_lt⟩, c - lam.rowLen (2 * m + 1), ?_, ?_⟩
  · change c - lam.rowLen (2 * m + 1) < (rem lam)[m]; rw [getElem_rem]; omega
  · refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
    rw [length_remAtLen] at hj₁; rw [getElem_remAtLen]
    by_cases hjm : j = m
    · subst hjm; rw [List.getElem_set_self, hrow (2 * j), ite_eq_left rfl,
        hrow (2 * j + 1), ite_eq_right (by omega)]
    · rw [List.getElem_set_ne (Ne.symm hjm), getElem_rem,
        hrow (2 * j), ite_eq_right (by omega), hrow (2 * j + 1), ite_eq_right (by omega)]

/-- When an odd-row `RIT` move preserves `(lam.colLen 0 + 1) / 2`, `rem μ` is directly a
`nimDigraph` option of `rem lam`. -/
theorem rem_adj_of_ritOddMove_of_colLen_eq {lam μ : YoungDiagram} (h : ritOddMove lam μ)
    (hcol : (μ.colLen 0 + 1) / 2 = (lam.colLen 0 + 1) / 2) :
    nimDigraph.Adj (rem lam) (rem μ) := by
  rw [rem_def μ, hcol]; exact remAtLen_adj_of_ritOddMove h

private lemma remAtLen_eq_rem_or_of_ritOddMove {lam μ : YoungDiagram} (h : ritOddMove lam μ) :
    remAtLen ((lam.colLen 0 + 1) / 2) μ = rem μ ∨
      (Odd (lam.colLen 0) ∧ rem μ ++ [0] = remAtLen ((lam.colLen 0 + 1) / 2) μ) := by
  obtain ⟨m, hm⟩ := ritOddMove_iff.mp h
  obtain ⟨c, hlo, hhi, hrow⟩ := ritRowMove_iff.mp hm
  have hle_col : μ.colLen 0 ≤ lam.colLen 0 :=
    YoungDiagram.colLen_le_of_le (le_of_ritRowMove ⟨c, hlo, hhi, hrow⟩) 0
  have hm_col : 2 * m < lam.colLen 0 := lt_colLen_zero_of_rowLen_pos (by omega)
  by_cases hlast : lam.colLen 0 = 2 * m + 1 ∧ c = 0
  · obtain ⟨hcol_eq, rfl⟩ := hlast
    right; refine ⟨⟨m, hcol_eq⟩, ?_⟩
    have hzero_2m : μ.rowLen (2 * m) = 0 := by rw [hrow (2 * m), ite_eq_left rfl]
    have hcol_μ : μ.colLen 0 = 2 * m := by
      refine le_antisymm (colLen_zero_le_iff_rowLen_eq_zero.mpr hzero_2m) ?_
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · exact Nat.zero_le _
      · have hprev_μ : 0 < μ.rowLen (2 * m - 1) := by
          rw [hrow (2 * m - 1), ite_eq_right (by omega)]
          exact lt_of_lt_of_le (by omega) (lam.rowLen_anti (2 * m - 1) (2 * m) (Nat.sub_le _ _))
        have := lt_colLen_zero_of_rowLen_pos hprev_μ; omega
    rw [remAtLen_eq_rem_append_replicate (by omega), hcol_μ, hcol_eq,
      show (2 * m + 1 + 1) / 2 - (2 * m + 1) / 2 = 1 by omega, List.replicate_one]
  · left
    have hcol_div : (μ.colLen 0 + 1) / 2 = (lam.colLen 0 + 1) / 2 := by
      refine le_antisymm (by omega) ?_
      by_cases hgt : 2 * m + 1 < lam.colLen 0
      · have hcol_μ : μ.colLen 0 = lam.colLen 0 := by
          refine le_antisymm hle_col ?_
          have hlast_μ : 0 < μ.rowLen (lam.colLen 0 - 1) := by
            rw [hrow (lam.colLen 0 - 1), ite_eq_right (by omega)]
            exact rowLen_pos_of_lt_colLen_zero (Nat.sub_lt (by omega) Nat.one_pos)
          have := lt_colLen_zero_of_rowLen_pos hlast_μ; omega
        rw [hcol_μ]
      · have hpos_μ : 0 < μ.rowLen (2 * m) := by rw [hrow (2 * m), ite_eq_left rfl]; omega
        have := lt_colLen_zero_of_rowLen_pos hpos_μ; omega
    rw [rem_def, hcol_div]

/-- General remnant transition for an odd-row `RIT` move. -/
theorem rem_adj_of_ritOddMove {lam μ : YoungDiagram} (h : ritOddMove lam μ) :
    nimDigraph.Adj (rem lam) (rem μ) ∨
      (Odd (lam.colLen 0) ∧ nimDigraph.Adj (rem lam) (rem μ ++ [0])) := by
  have hadj := remAtLen_adj_of_ritOddMove h
  rcases remAtLen_eq_rem_or_of_ritOddMove h with heq | ⟨hodd, heq⟩
  · exact .inl (heq ▸ hadj)
  · exact .inr ⟨hodd, heq ▸ hadj⟩

/-- Converse of `remAtLen_adj_of_ritOddMove`: every `nimDigraph` move `rem lam → p` is realized
by a unique `μ` with `ritOddMove lam μ`, `core μ = core lam`, and
`remAtLen ((lam.colLen 0 + 1) / 2) μ = p`. -/
theorem exists_unique_ritOddMove_of_nim_adj {lam : YoungDiagram} {p : List ℕ}
    (hp : nimDigraph.Adj (rem lam) p) :
    ∃! μ : YoungDiagram, ritOddMove lam μ ∧ core μ = core lam ∧
      remAtLen ((lam.colLen 0 + 1) / 2) μ = p := by
  obtain ⟨i, d, hd, hp_eq⟩ := nimDigraph_adj_iff.mp hp
  have hi : i.1 < (lam.colLen 0 + 1) / 2 := by simpa [length_rem] using i.isLt
  have hget := getElem_rem lam i.1 i.isLt
  change d < (rem lam)[i.1] at hd
  let c := lam.rowLen (2 * i.1 + 1) + d
  have hlo : lam.rowLen (2 * i.1 + 1) ≤ c := Nat.le_add_right _ _
  have hhi : c < lam.rowLen (2 * i.1) := by omega
  let μ := ritRowReduce lam (2 * i.1) c hlo hhi.le
  have hrow_μ : ritRowMove (2 * i.1) lam μ :=
    ⟨c, hlo, hhi, fun j ↦ rowLen_ritRowReduce lam (2 * i.1) c hlo hhi.le j⟩
  have hodd_μ : ritOddMove lam μ := ritOddMove_iff.mpr ⟨i.1, hrow_μ⟩
  have hrem_μ : remAtLen ((lam.colLen 0 + 1) / 2) μ = p := by
    rw [hp_eq]
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
    rw [length_remAtLen] at hj₁; rw [getElem_remAtLen]
    by_cases hji : j = i.1
    · subst hji; rw [List.getElem_set_self, rowLen_ritRowReduce, ite_eq_left rfl,
        rowLen_ritRowReduce, ite_eq_right (by omega)]; dsimp [c]; omega
    · rw [List.getElem_set_ne (Ne.symm hji), getElem_rem, rowLen_ritRowReduce,
        ite_eq_right (by omega), rowLen_ritRowReduce, ite_eq_right (by omega)]
  refine ⟨μ, ⟨hodd_μ, core_eq_of_ritOddMove hodd_μ, hrem_μ⟩, ?_⟩
  rintro μ' ⟨hodd', hc', hrem'⟩
  obtain ⟨m', hm'⟩ := ritOddMove_iff.mp hodd'
  have hcol_le : lam.colLen 0 ≤ 2 * ((lam.colLen 0 + 1) / 2) := by omega
  exact eq_of_core_eq_of_remAtLen_eq
    ((YoungDiagram.colLen_le_of_le (le_of_ritRowMove hm') 0).trans hcol_le)
    ((YoungDiagram.colLen_le_of_le (le_of_ritRowMove hrow_μ) 0).trans hcol_le)
    (hc'.trans (core_eq_of_ritOddMove hodd_μ).symm) (hrem'.trans hrem_μ.symm)

/-- When a `nimDigraph` move `rem lam → p` does not shrink the last row of an odd-row diagram to
`0`, the realizing odd-row `RIT` move satisfies `rem μ = p`. -/
theorem exists_ritOddMove_rem_eq_of_nim_adj {lam : YoungDiagram} {p : List ℕ}
    (hp : nimDigraph.Adj (rem lam) p)
    (hlast : Even (lam.colLen 0) ∨ p.getLast? ≠ some 0) :
    ∃ μ : YoungDiagram, ritOddMove lam μ ∧ core μ = core lam ∧ rem μ = p := by
  obtain ⟨μ, ⟨hodd, hc, hremAt⟩, _⟩ := exists_unique_ritOddMove_of_nim_adj hp
  refine ⟨μ, hodd, hc, ?_⟩
  rcases remAtLen_eq_rem_or_of_ritOddMove hodd with heq | ⟨hodd_col, heq⟩
  · exact heq.symm.trans hremAt
  · exfalso; rcases hlast with heven | hne
    · exact Nat.not_even_iff_odd.mpr hodd_col heven
    · have hp_eq : rem μ ++ [0] = p := heq.trans hremAt
      exact hne (by rw [← hp_eq, List.getLast?_append_of_ne_nil _ (by decide)]; rfl)

/-- General realization of `nimDigraph.Adj (rem lam) p` as an odd-row `RIT` move `μ`. -/
theorem exists_ritOddMove_rem_eq_or_of_nim_adj {lam : YoungDiagram} {p : List ℕ}
    (hp : nimDigraph.Adj (rem lam) p) :
    ∃ μ : YoungDiagram, ritOddMove lam μ ∧ core μ = core lam ∧
      remAtLen ((lam.colLen 0 + 1) / 2) μ = p ∧
      (rem μ = p ∨ (Odd (lam.colLen 0) ∧ rem μ ++ [0] = p)) := by
  obtain ⟨μ, ⟨hodd, hc, hremAt⟩, _⟩ := exists_unique_ritOddMove_of_nim_adj hp
  refine ⟨μ, hodd, hc, hremAt, ?_⟩
  rcases remAtLen_eq_rem_or_of_ritOddMove hodd with heq | ⟨hodd_col, heq⟩
  · exact .inl (heq.symm.trans hremAt)
  · exact .inr ⟨hodd_col, heq.trans hremAt⟩

/-- Explicit bijection between odd-row `RIT` moves out of `lam` and `nimDigraph` moves out of
`rem lam`. -/
noncomputable def remOddEquiv (lam : YoungDiagram) :
    {μ : YoungDiagram // ritOddMove lam μ} ≃ {p : List ℕ // nimDigraph.Adj (rem lam) p} where
  toFun μ := ⟨remAtLen ((lam.colLen 0 + 1) / 2) μ.1, remAtLen_adj_of_ritOddMove μ.2⟩
  invFun p :=
    ⟨Classical.choose (exists_unique_ritOddMove_of_nim_adj p.2).exists,
      (Classical.choose_spec (exists_unique_ritOddMove_of_nim_adj p.2).exists).1⟩
  left_inv μ := Subtype.ext <| by
    have hex := exists_unique_ritOddMove_of_nim_adj (remAtLen_adj_of_ritOddMove μ.2)
    exact hex.unique (Classical.choose_spec hex.exists) ⟨μ.2, core_eq_of_ritOddMove μ.2, rfl⟩
  right_inv p := Subtype.ext
    (Classical.choose_spec (exists_unique_ritOddMove_of_nim_adj p.2).exists).2.2

/-- Forward evaluation of `remOddEquiv`. -/
@[simp]
theorem remOddEquiv_apply (lam : YoungDiagram) (μ : {μ : YoungDiagram // ritOddMove lam μ}) :
    (remOddEquiv lam μ).1 = remAtLen ((lam.colLen 0 + 1) / 2) μ.1 := by rfl

/-- Evaluation of `remAtLen ((lam.colLen 0 + 1) / 2)` on `remOddEquiv.symm`. -/
@[simp]
theorem remAtLen_remOddEquiv_symm (lam : YoungDiagram)
    (p : {p : List ℕ // nimDigraph.Adj (rem lam) p}) :
    remAtLen ((lam.colLen 0 + 1) / 2) ((remOddEquiv lam).symm p).1 = p.1 :=
  congrArg Subtype.val ((remOddEquiv lam).apply_symm_apply p)

/-- Every inverse image under `remOddEquiv lam` preserves `core lam`. -/
theorem core_remOddEquiv_symm (lam : YoungDiagram)
    (p : {p : List ℕ // nimDigraph.Adj (rem lam) p}) :
    core ((remOddEquiv lam).symm p).1 = core lam :=
  core_eq_of_ritOddMove ((remOddEquiv lam).symm p).2

/-- Concrete witness of the odd-length trailing-zero discrepancy on `ofRows ![1]`. -/
theorem oddtonim_trailingZero_counterexample :
    let lam := ofRows ![1]
    ritOddMove lam ⊥ ∧ ¬ nimDigraph.Adj (rem lam) (rem ⊥) ∧
      rem lam = [1] ∧ rem ⊥ = [] ∧
      remAtLen ((lam.colLen 0 + 1) / 2) ⊥ = [0] ∧ nimDigraph.Adj [1] [0] := by
  dsimp only
  let lam := ofRows ![1]
  have hcol : lam.colLen 0 = 1 :=
    colLen_zero_ofRows_eq_of_pos _ _ (fun i ↦ by fin_cases i; decide)
  have hodd : ritOddMove lam ⊥ := by
    refine ritOddMove_iff.mpr ⟨0, 0, by simp [lam], by simp [lam], fun j ↦ ?_⟩
    rw [YoungDiagram.rowLen_bot]; rcases eq_or_ne j 0 with rfl | hj
    · rfl
    · rw [ite_eq_right hj]; simp [lam, show ¬ j < 1 by omega]
  have hrem_lam : rem lam = [1] := by
    refine List.ext_getElem (by simp [hcol]) fun i hi₁ hi₂ ↦ ?_
    rw [length_rem, hcol] at hi₁; interval_cases i; simp [lam]
  have hremAt : remAtLen ((lam.colLen 0 + 1) / 2) ⊥ = [0] := by
    refine List.ext_getElem (by simp [hcol]) fun i hi₁ hi₂ ↦ ?_
    rw [length_remAtLen, hcol] at hi₁; interval_cases i; simp
  have hnot_adj : ¬ nimDigraph.Adj (rem lam) (rem ⊥) := fun hadj ↦ by
    have hlen := nimDigraph_length_eq_of_adj hadj; rw [rem_bot, hrem_lam] at hlen; simp at hlen
  exact ⟨hodd, hnot_adj, hrem_lam, rem_bot, hremAt, ⟨⟨0, by decide⟩, 0, by decide, rfl⟩⟩

end OddToNim

/-! ### 5. Even-row RIT moves and the mirror odd-row response -/

section TwoMoveRem

/-- Every even-row `RIT` move requires `2 ≤ lam.colLen 0`. -/
theorem two_le_colLen_of_ritEvenMove {lam μ : YoungDiagram} (h : ritEvenMove lam μ) :
    2 ≤ lam.colLen 0 := by
  obtain ⟨m, hm⟩ := ritEvenMove_iff.mp h
  obtain ⟨c, _, hhi, _⟩ := ritRowMove_iff.mp hm
  have := lt_colLen_zero_of_rowLen_pos (lam := lam) (i := 2 * m + 1) (by omega); omega

/-- Mirror odd-row response to an even-row move `ritRowMove (2 * m + 1) lam μ`, reducing row
`2 * m` by `lam.rowLen (2 * m + 1) - μ.rowLen (2 * m + 1)`. -/
def ritMirrorOdd (m : ℕ) {lam μ : YoungDiagram} (h : ritRowMove (2 * m + 1) lam μ) :
    YoungDiagram :=
  have hc_lo : μ.rowLen (2 * m + 1) ≤
      lam.rowLen (2 * m) - (lam.rowLen (2 * m + 1) - μ.rowLen (2 * m + 1)) := by
    have := lam.rowLen_anti (2 * m) (2 * m + 1) (Nat.le_succ _); have := h.rowLen_lt; omega
  have hc_hi :
      lam.rowLen (2 * m) - (lam.rowLen (2 * m + 1) - μ.rowLen (2 * m + 1)) ≤ μ.rowLen (2 * m) := by
    rw [h.rowLen_eq_of_ne (j := 2 * m) (by omega)]; exact Nat.sub_le _ _
  ritRowReduce μ (2 * m)
    (lam.rowLen (2 * m) - (lam.rowLen (2 * m + 1) - μ.rowLen (2 * m + 1))) hc_lo hc_hi

/-- Row lengths of `ritMirrorOdd m h`. -/
@[simp]
theorem rowLen_ritMirrorOdd (m : ℕ) {lam μ : YoungDiagram} (h : ritRowMove (2 * m + 1) lam μ)
    (j : ℕ) :
    (ritMirrorOdd m h).rowLen j =
      if j = 2 * m then lam.rowLen (2 * m) - (lam.rowLen (2 * m + 1) - μ.rowLen (2 * m + 1))
      else μ.rowLen j := by
  rw [ritMirrorOdd, rowLen_ritRowReduce]

/-- `ritMirrorOdd m h` is a legal `RIT` move on row `2 * m` from `μ`. -/
theorem ritRowMove_ritMirrorOdd (m : ℕ) {lam μ : YoungDiagram}
    (h : ritRowMove (2 * m + 1) lam μ) : ritRowMove (2 * m) μ (ritMirrorOdd m h) := by
  have := lam.rowLen_anti (2 * m) (2 * m + 1) (Nat.le_succ _); have := h.rowLen_lt
  refine ⟨lam.rowLen (2 * m) - (lam.rowLen (2 * m + 1) - μ.rowLen (2 * m + 1)), by omega, ?_,
    fun j ↦ rowLen_ritMirrorOdd m h j⟩
  rw [h.rowLen_eq_of_ne (j := 2 * m) (by omega)]; omega

/-- `ritMirrorOdd m h` is an odd-row `RIT` move from `μ`. -/
theorem ritOddMove_ritMirrorOdd (m : ℕ) {lam μ : YoungDiagram}
    (h : ritRowMove (2 * m + 1) lam μ) : ritOddMove μ (ritMirrorOdd m h) :=
  ritOddMove_iff.mpr ⟨m, ritRowMove_ritMirrorOdd m h⟩

/-- The mirror odd-row response restores `remAtLen ((lam.colLen 0 + 1) / 2)`. -/
theorem remAtLen_ritMirrorOdd (m : ℕ) {lam μ : YoungDiagram}
    (h : ritRowMove (2 * m + 1) lam μ) :
    remAtLen ((lam.colLen 0 + 1) / 2) (ritMirrorOdd m h) = rem lam := by
  have := lam.rowLen_anti (2 * m) (2 * m + 1) (Nat.le_succ _); have := h.rowLen_lt
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_remAtLen, getElem_rem, rowLen_ritMirrorOdd, rowLen_ritMirrorOdd]
  by_cases him : i = m
  · subst him; rw [ite_eq_left rfl, ite_eq_right (by omega)]; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega),
      h.rowLen_eq_of_ne (j := 2 * i) (by omega), h.rowLen_eq_of_ne (j := 2 * i + 1) (by omega)]

/-- Given any even-row `RIT` move `ritEvenMove lam μ`, there exists an odd-row `RIT` move
`ritOddMove μ ν` restoring `remAtLen ((lam.colLen 0 + 1) / 2) ν = rem lam` (noting that
`ritEvenMove lam μ` automatically implies `2 ≤ lam.colLen 0` by
`two_le_colLen_of_ritEvenMove`). -/
theorem exists_ritOddMove_remAtLen_eq_of_ritEvenMove {lam μ : YoungDiagram}
    (h : ritEvenMove lam μ) :
    ∃ ν : YoungDiagram, ritOddMove μ ν ∧ remAtLen ((lam.colLen 0 + 1) / 2) ν = rem lam := by
  obtain ⟨m, hm⟩ := ritEvenMove_iff.mp h
  exact ⟨ritMirrorOdd m hm, ritOddMove_ritMirrorOdd m hm, remAtLen_ritMirrorOdd m hm⟩

private lemma rem_ritMirrorOdd_eq_or (m : ℕ) {lam μ : YoungDiagram}
    (h : ritRowMove (2 * m + 1) lam μ) :
    rem (ritMirrorOdd m h) = rem lam ∨
      (μ.rowLen (2 * m + 1) = 0 ∧ lam.rowLen (2 * m) = lam.rowLen (2 * m + 1) ∧
        Even (lam.colLen 0) ∧ rem (ritMirrorOdd m h) ++ [0] = rem lam) := by
  have hcol_le : (ritMirrorOdd m h).colLen 0 ≤ lam.colLen 0 := YoungDiagram.colLen_le_of_le
    ((le_of_ritRowMove (ritRowMove_ritMirrorOdd m h)).trans (le_of_ritRowMove h)) 0
  have := lam.rowLen_anti (2 * m) (2 * m + 1) (Nat.le_succ _); have := h.rowLen_lt
  have hcol2m2 : 2 * m + 2 ≤ lam.colLen 0 := lt_colLen_zero_of_rowLen_pos (by omega)
  by_cases hdrop : μ.rowLen (2 * m + 1) = 0 ∧ lam.rowLen (2 * m) = lam.rowLen (2 * m + 1)
  · right; obtain ⟨hμ0, hlam_eq⟩ := hdrop
    have hlam2m2 : lam.rowLen (2 * m + 2) = 0 := by
      have := h.rowLen_eq_of_ne (j := 2 * m + 2) (by omega) ▸
        μ.rowLen_anti (2 * m + 1) (2 * m + 2) (Nat.le_succ _); omega
    have hcol_lam : lam.colLen 0 = 2 * m + 2 :=
      le_antisymm (colLen_zero_le_iff_rowLen_eq_zero.mpr hlam2m2) hcol2m2
    have hν2m : (ritMirrorOdd m h).rowLen (2 * m) = 0 := by
      rw [rowLen_ritMirrorOdd, ite_eq_left rfl, hμ0, hlam_eq]; omega
    have hcol_ν : (ritMirrorOdd m h).colLen 0 = 2 * m := by
      refine le_antisymm (colLen_zero_le_iff_rowLen_eq_zero.mpr hν2m) ?_
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · exact Nat.zero_le _
      · have hpos_ν : 0 < (ritMirrorOdd m h).rowLen (2 * m - 1) := by
          rw [rowLen_ritMirrorOdd, ite_eq_right (by omega), h.rowLen_eq_of_ne (by omega)]
          exact lt_of_lt_of_le (by omega) (lam.rowLen_anti (2 * m - 1) (2 * m + 1) (by omega))
        have := lt_colLen_zero_of_rowLen_pos hpos_ν; omega
    refine ⟨hμ0, hlam_eq, ⟨m + 1, by omega⟩, ?_⟩
    rw [← remAtLen_ritMirrorOdd m h, remAtLen_eq_rem_append_replicate (by omega),
      show (lam.colLen 0 + 1) / 2 - ((ritMirrorOdd m h).colLen 0 + 1) / 2 = 1 by
        rw [hcol_ν, hcol_lam]; omega, List.replicate_one]
  · left
    have hdiv_eq : ((ritMirrorOdd m h).colLen 0 + 1) / 2 = (lam.colLen 0 + 1) / 2 := by
      refine le_antisymm (by omega) ?_
      by_cases hgt : 2 * m + 2 < lam.colLen 0
      · have hcol_ν : (ritMirrorOdd m h).colLen 0 = lam.colLen 0 := by
          refine le_antisymm hcol_le ?_
          have hlast_ν : 0 < (ritMirrorOdd m h).rowLen (lam.colLen 0 - 1) := by
            rw [rowLen_ritMirrorOdd, ite_eq_right (by omega), h.rowLen_eq_of_ne (by omega)]
            exact rowLen_pos_of_lt_colLen_zero (Nat.sub_lt (by omega) Nat.one_pos)
          have := lt_colLen_zero_of_rowLen_pos hlast_ν; omega
        rw [hcol_ν]
      · have hcol_lam : lam.colLen 0 = 2 * m + 2 := by omega
        rw [hcol_lam]
        by_cases hμ0 : 0 < μ.rowLen (2 * m + 1)
        · have hν_pos : 0 < (ritMirrorOdd m h).rowLen (2 * m + 1) := by
            rw [rowLen_ritMirrorOdd, ite_eq_right (by omega)]; exact hμ0
          have := lt_colLen_zero_of_rowLen_pos hν_pos; omega
        · have hν_pos : 0 < (ritMirrorOdd m h).rowLen (2 * m) := by
            rw [rowLen_ritMirrorOdd, ite_eq_left rfl, Nat.eq_zero_of_not_pos hμ0]; omega
          have := lt_colLen_zero_of_rowLen_pos hν_pos; omega
    rw [rem_def, hdiv_eq, remAtLen_ritMirrorOdd]

/-- When an even-row `RIT` move does not simultaneously empty row `2 * m + 1` with
`lam.rowLen (2 * m) = lam.rowLen (2 * m + 1)`, the mirror odd-row response gives
`rem ν = rem lam`. -/
theorem exists_ritOddMove_rem_eq_of_ritEvenMove {m : ℕ} {lam μ : YoungDiagram}
    (h : ritRowMove (2 * m + 1) lam μ)
    (hne : ¬ (μ.rowLen (2 * m + 1) = 0 ∧ lam.rowLen (2 * m) = lam.rowLen (2 * m + 1))) :
    ∃ ν : YoungDiagram, ritOddMove μ ν ∧ rem ν = rem lam := by
  refine ⟨ritMirrorOdd m h, ritOddMove_ritMirrorOdd m h, ?_⟩
  rcases rem_ritMirrorOdd_eq_or m h with heq | ⟨h1, h2, _⟩
  · exact heq
  · exact (hne ⟨h1, h2⟩).elim

/-- General two-move remnant restoration: for any even-row `RIT` move `μ` from `lam`, there exists
an odd-row `RIT` move `ν` from `μ` with
`rem ν = rem lam ∨ (Even (lam.colLen 0) ∧ rem ν ++ [0] = rem lam)`. -/
theorem exists_ritOddMove_rem_eq_or_of_ritEvenMove {lam μ : YoungDiagram}
    (h : ritEvenMove lam μ) :
    ∃ ν : YoungDiagram, ritOddMove μ ν ∧
      (rem ν = rem lam ∨ (Even (lam.colLen 0) ∧ rem ν ++ [0] = rem lam)) := by
  obtain ⟨m, hm⟩ := ritEvenMove_iff.mp h
  refine ⟨ritMirrorOdd m hm, ritOddMove_ritMirrorOdd m hm, ?_⟩
  rcases rem_ritMirrorOdd_eq_or m hm with heq | ⟨_, _, heven, heq⟩
  · exact .inl heq
  · exact .inr ⟨heven, heq⟩

/-- Unconditional normal-Grundy invariance for the mirror odd-row response to an even-row `RIT`
move. -/
theorem exists_ritOddMove_grundy_rem_eq_of_ritEvenMove {lam μ : YoungDiagram}
    (h : ritEvenMove lam μ) :
    ∃ ν : YoungDiagram, ritOddMove μ ν ∧
      nimDigraph.grundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite (rem ν) =
        nimDigraph.grundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite (rem lam) := by
  obtain ⟨ν, hodd, heq | ⟨_, heq⟩⟩ := exists_ritOddMove_rem_eq_or_of_ritEvenMove h
  · exact ⟨ν, hodd, congrArg _ heq⟩
  · exact ⟨ν, hodd, by rw [← nimDigraph_grundy_append_zero (rem ν), heq]⟩

/-- Unconditional misère-Grundy invariance for the mirror odd-row response to an even-row `RIT`
move. -/
theorem exists_ritOddMove_misereGrundy_rem_eq_of_ritEvenMove {lam μ : YoungDiagram}
    (h : ritEvenMove lam μ) :
    ∃ ν : YoungDiagram, ritOddMove μ ν ∧
      nimDigraph.misereGrundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite (rem ν) =
        nimDigraph.misereGrundy nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite
          (rem lam) := by
  obtain ⟨ν, hodd, heq | ⟨_, heq⟩⟩ := exists_ritOddMove_rem_eq_or_of_ritEvenMove h
  · exact ⟨ν, hodd, congrArg _ heq⟩
  · exact ⟨ν, hodd, by rw [← nimDigraph_misereGrundy_append_zero (rem ν), heq]⟩

/-- Unconditional Conway-pair invariance for the mirror odd-row response to an even-row `RIT`
move. -/
theorem exists_ritOddMove_conwayPair_rem_eq_of_ritEvenMove {lam μ : YoungDiagram}
    (h : ritEvenMove lam μ) :
    ∃ ν : YoungDiagram, ritOddMove μ ν ∧
      nimDigraph.conwayPair nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite (rem ν) =
        nimDigraph.conwayPair nimDigraph_wellFounded_flip nimDigraph_isOutLocallyFinite
          (rem lam) := by
  obtain ⟨ν, hodd, heq | ⟨_, heq⟩⟩ := exists_ritOddMove_rem_eq_or_of_ritEvenMove h
  · exact ⟨ν, hodd, congrArg _ heq⟩
  · exact ⟨ν, hodd, by rw [← nimDigraph_conwayPair_append_zero (rem ν), heq]⟩

/-- Concrete witness of the even-length trailing-zero discrepancy on `ofRows ![1, 1]`. -/
theorem two_move_rem_trailingZero_counterexample :
    let lam := ofRows ![1, 1]
    let μ := ofRows ![1]
    ritEvenMove lam μ ∧ ritOddMove μ ⊥ ∧ rem lam = [0] ∧ rem ⊥ = [] ∧
      remAtLen ((lam.colLen 0 + 1) / 2) ⊥ = [0] := by
  dsimp only
  let lam := ofRows ![1, 1]; let μ := ofRows ![1]
  have hcol_lam : lam.colLen 0 = 2 :=
    colLen_zero_ofRows_eq_of_pos _ _ (fun i ↦ by fin_cases i <;> decide)
  have heven : ritEvenMove lam μ := by
    refine ritEvenMove_iff.mpr ⟨0, 0, by simp [lam], by simp [lam], fun j ↦ ?_⟩
    rcases lt_or_ge j 2 with hj | hj
    · interval_cases j <;> simp [lam, μ]
    · rw [ite_eq_right (by omega)]; simp [lam, μ, show ¬ j < 2 by omega, show ¬ j < 1 by omega]
  have hodd : ritOddMove μ ⊥ := by
    refine ritOddMove_iff.mpr ⟨0, 0, by simp [μ], by simp [μ], fun j ↦ ?_⟩
    rw [YoungDiagram.rowLen_bot]; rcases eq_or_ne j 0 with rfl | hj
    · rfl
    · rw [ite_eq_right hj]; simp [μ, show ¬ j < 1 by omega]
  have hrem_lam : rem lam = [0] := by
    refine List.ext_getElem (by simp [hcol_lam]) fun i hi₁ hi₂ ↦ ?_
    rw [length_rem, hcol_lam] at hi₁; interval_cases i; simp [lam]
  have hremAt : remAtLen ((lam.colLen 0 + 1) / 2) ⊥ = [0] := by
    refine List.ext_getElem (by simp [hcol_lam]) fun i hi₁ hi₂ ↦ ?_
    rw [length_remAtLen, hcol_lam] at hi₁; interval_cases i; simp
  exact ⟨heven, hodd, hrem_lam, rem_bot, hremAt⟩

end TwoMoveRem

end Papers.arxiv_2509_03390
