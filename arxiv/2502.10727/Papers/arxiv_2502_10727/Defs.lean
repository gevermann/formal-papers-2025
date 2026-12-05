module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Pan, Jeffrey Remmel, "Counting
   alternating permutations with restricted prefix and suffix", arXiv:2502.10727,
   https://arxiv.org/abs/2502.10727. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AlternatingPerm.Basic
public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Definitions, Prefix/Suffix Sets, Length-4 Patterns, and Complement Duality

Core definitions and basic structural lemmas for Ran Pan and Jeffrey Remmel, *"Counting
alternating permutations with restricted prefix and suffix"* (`arXiv:2502.10727`):
up-down alternating permutations `Equiv.Perm.upDownPerms n` ($A_n$), up-up-down and
up-up-up-down permutations, prefix-restricted sets $A^P(n)$ and prefix-and-suffix sets $A^P_Q(n)$
via `Equiv.Perm.blockStandardize`, value-gap sets ($\sigma_1 - \sigma_3 \ge 2$,
$\sigma_3 - \sigma_1 \ge 2$, $\sigma_2 > \max\{\sigma_1, \sigma_3\} + 1$), explicit patterns in
$A_3$ and $A_4$, and complement duality $\sigma^c = \mathrm{revPerm} \cdot \sigma \cdot
\mathrm{revPerm}$.

## Main declarations

* `Papers.arxiv_2502_10727.IsUpUpDown`, `Papers.arxiv_2502_10727.upUpDownPerms`,
  `Papers.arxiv_2502_10727.IsUpUpUpDown`, `Papers.arxiv_2502_10727.upUpUpDownPerms`:
  up-up-down and up-up-up-down permutations on `Fin n`.
* `Papers.arxiv_2502_10727.prefixAltSet`, `Papers.arxiv_2502_10727.suffixAltSet`,
  `Papers.arxiv_2502_10727.prefixSuffixAltSet`: sets $A^P(n)$, $A_Q(n)$, and $A^P_Q(n)$ of
  up-down permutations with restricted prefix and/or suffix.
* `Papers.arxiv_2502_10727.prefixGap231Set`, `Papers.arxiv_2502_10727.prefixGap132Set`,
  `Papers.arxiv_2502_10727.prefixMidGap132Set`,
  `Papers.arxiv_2502_10727.prefixMidGap231Set`,
  `Papers.arxiv_2502_10727.prefixMidGapMaxSet`: value-gap sets from Section 2.
* `Papers.arxiv_2502_10727.pat231`, `pat132`, `pat1324`, `pat1423`, `pat2314`, `pat2413`,
  `pat3412`: canonical length-3 and length-4 patterns, and `upDownPerms_four_eq` ($|A_4| = 5$).
* `Papers.arxiv_2502_10727.paperComplement`,
  `Papers.arxiv_2502_10727.card_prefixSuffixAltSet_paperComplement`: complement symmetry on
  $A_{2n}$.

## Source correspondence

Corresponds to Section 1 (`main.tex:183-210`) and pattern definitions in Sections 2–4
(`main.tex:213-775`) of `main.tex` (`arXiv:2502.10727`).

## Source discrepancies

See `Papers/arxiv_2502_10727/Errata.lean` and `Papers/arxiv_2502_10727/README.md` for verified
discrepancies (`main.tex:431` defines pattern `1423` with `σ₁ < σ₄ < σ₂ < σ₃` instead of
`σ₁ < σ₃ < σ₄ < σ₂`; formalization uses the actual pattern `1423`).
-/

public section

namespace Papers.arxiv_2502_10727

open Equiv

/-! ### Up-up-down and up-up-up-down permutations -/

/-- A permutation `σ : Perm (Fin n)` is *up-up-down* (`up-up-down-up-down-...`) if
`σ 0 < σ 1 < σ 2 > σ 3 < σ 4 > ...`, i.e. `σ j < σ (j + 1)` for `j = 0` or odd `j`, and
`σ (j + 1) < σ j` for nonzero even `j`. -/
def IsUpUpDown {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∀ j : ℕ, (hj : j + 1 < n) →
    if j = 0 ∨ ¬ Even j then σ ⟨j, by omega⟩ < σ ⟨j + 1, hj⟩
    else σ ⟨j + 1, hj⟩ < σ ⟨j, by omega⟩

theorem isUpUpDown_def {n : ℕ} (σ : Perm (Fin n)) :
    IsUpUpDown σ ↔
      ∀ j : ℕ, (hj : j + 1 < n) →
        if j = 0 ∨ ¬ Even j then σ ⟨j, by omega⟩ < σ ⟨j + 1, hj⟩
        else σ ⟨j + 1, hj⟩ < σ ⟨j, by omega⟩ := Iff.rfl

@[simp, grind =]
theorem isUpUpDown_iff {n : ℕ} (σ : Perm (Fin n)) :
    IsUpUpDown σ ↔
      ∀ j : ℕ, (hj : j + 1 < n) →
        if j = 0 ∨ ¬ Even j then σ ⟨j, by omega⟩ < σ ⟨j + 1, hj⟩
        else σ ⟨j + 1, hj⟩ < σ ⟨j, by omega⟩ := Iff.rfl

/-- Computable decidability of `IsUpUpDown`. -/
@[instance_reducible]
def instDecidablePredIsUpUpDown (n : ℕ) : DecidablePred (@IsUpUpDown n) := fun σ ↦
  decidable_of_iff
    (∀ j : Fin (n - 1),
      if j.val = 0 ∨ ¬ Even j.val then σ ⟨j.val, by omega⟩ < σ ⟨j.val + 1, by omega⟩
      else σ ⟨j.val + 1, by omega⟩ < σ ⟨j.val, by omega⟩)
    ⟨fun h j hj ↦ h ⟨j, by omega⟩, fun h j ↦ h j.val (by omega)⟩

/-- The finset of up-up-down permutations in `Perm (Fin n)`. -/
def upUpDownPerms (n : ℕ) : Finset (Perm (Fin n)) :=
  let _ := instDecidablePredIsUpUpDown n
  Finset.univ.filter IsUpUpDown

theorem upUpDownPerms_def (n : ℕ) :
    upUpDownPerms n =
      let _ := instDecidablePredIsUpUpDown n
      Finset.univ.filter IsUpUpDown := (rfl)

@[simp, grind =]
theorem mem_upUpDownPerms_iff {n : ℕ} {σ : Perm (Fin n)} :
    σ ∈ upUpDownPerms n ↔ IsUpUpDown σ := by
  let _ := instDecidablePredIsUpUpDown n
  simp [upUpDownPerms_def]

/-- A permutation `σ : Perm (Fin n)` is *up-up-up-down* (`up-up-up-down-up-down-...`) if
`σ 0 < σ 1 < σ 2 < σ 3 > σ 4 < ...`, i.e. `σ j < σ (j + 1)` for `j = 1` or even `j`, and
`σ (j + 1) < σ j` for odd `j ≥ 3`. -/
def IsUpUpUpDown {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∀ j : ℕ, (hj : j + 1 < n) →
    if j = 1 ∨ Even j then σ ⟨j, by omega⟩ < σ ⟨j + 1, hj⟩
    else σ ⟨j + 1, hj⟩ < σ ⟨j, by omega⟩

theorem isUpUpUpDown_def {n : ℕ} (σ : Perm (Fin n)) :
    IsUpUpUpDown σ ↔
      ∀ j : ℕ, (hj : j + 1 < n) →
        if j = 1 ∨ Even j then σ ⟨j, by omega⟩ < σ ⟨j + 1, hj⟩
        else σ ⟨j + 1, hj⟩ < σ ⟨j, by omega⟩ := Iff.rfl

@[simp, grind =]
theorem isUpUpUpDown_iff {n : ℕ} (σ : Perm (Fin n)) :
    IsUpUpUpDown σ ↔
      ∀ j : ℕ, (hj : j + 1 < n) →
        if j = 1 ∨ Even j then σ ⟨j, by omega⟩ < σ ⟨j + 1, hj⟩
        else σ ⟨j + 1, hj⟩ < σ ⟨j, by omega⟩ := Iff.rfl

/-- Computable decidability of `IsUpUpUpDown`. -/
@[instance_reducible]
def instDecidablePredIsUpUpUpDown (n : ℕ) : DecidablePred (@IsUpUpUpDown n) := fun σ ↦
  decidable_of_iff
    (∀ j : Fin (n - 1),
      if j.val = 1 ∨ Even j.val then σ ⟨j.val, by omega⟩ < σ ⟨j.val + 1, by omega⟩
      else σ ⟨j.val + 1, by omega⟩ < σ ⟨j.val, by omega⟩)
    ⟨fun h j hj ↦ h ⟨j, by omega⟩, fun h j ↦ h j.val (by omega)⟩

/-- The finset of up-up-up-down permutations in `Perm (Fin n)`. -/
def upUpUpDownPerms (n : ℕ) : Finset (Perm (Fin n)) :=
  let _ := instDecidablePredIsUpUpUpDown n
  Finset.univ.filter IsUpUpUpDown

theorem upUpUpDownPerms_def (n : ℕ) :
    upUpUpDownPerms n =
      let _ := instDecidablePredIsUpUpUpDown n
      Finset.univ.filter IsUpUpUpDown := (rfl)

@[simp, grind =]
theorem mem_upUpUpDownPerms_iff {n : ℕ} {σ : Perm (Fin n)} :
    σ ∈ upUpUpDownPerms n ↔ IsUpUpUpDown σ := by
  let _ := instDecidablePredIsUpUpUpDown n
  simp [upUpUpDownPerms_def]

/-! ### Prefix and suffix restricted alternating permutation sets -/

/-- The set $A^P(n)$ of up-down permutations `σ ∈ upDownPerms n` whose length-`k` prefix
standardizes to `P : Perm (Fin k)` (empty when `n < k`). -/
def prefixAltSet {k : ℕ} (P : Perm (Fin k)) (n : ℕ) : Finset (Perm (Fin n)) :=
  if h : k ≤ n then
    (Perm.upDownPerms n).filter fun σ ↦ σ.blockStandardize 0 k (by omega) = P
  else ∅

theorem prefixAltSet_def {k : ℕ} (P : Perm (Fin k)) (n : ℕ) :
    prefixAltSet P n =
      if h : k ≤ n then
        (Perm.upDownPerms n).filter fun σ ↦ σ.blockStandardize 0 k (by omega) = P
      else ∅ := (rfl)

@[simp, grind =]
theorem prefixAltSet_of_lt {k n : ℕ} (P : Perm (Fin k)) (h : n < k) :
    prefixAltSet P n = ∅ := by
  rw [prefixAltSet_def]
  split_ifs
  · omega
  · rfl

@[simp, grind =]
theorem mem_prefixAltSet_iff {k n : ℕ} {P : Perm (Fin k)} {σ : Perm (Fin n)} :
    σ ∈ prefixAltSet P n ↔
      ∃ h : k ≤ n, σ.IsUpDown ∧ σ.blockStandardize 0 k (by omega) = P := by
  rw [prefixAltSet_def]
  split_ifs with h
  · simp only [Finset.mem_filter, Perm.mem_upDownPerms_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨h', _⟩
    exact h h'

theorem mem_prefixAltSet_iff_of_le {k n : ℕ} (h : k ≤ n) {P : Perm (Fin k)}
    {σ : Perm (Fin n)} :
    σ ∈ prefixAltSet P n ↔ σ.IsUpDown ∧ σ.blockStandardize 0 k (by omega) = P := by
  simp [h]

/-- The set $A_Q(n)$ of up-down permutations `σ ∈ upDownPerms n` whose length-`m` suffix
standardizes to `Q : Perm (Fin m)` (empty when `n < m`). -/
def suffixAltSet {m : ℕ} (Q : Perm (Fin m)) (n : ℕ) : Finset (Perm (Fin n)) :=
  if h : m ≤ n then
    (Perm.upDownPerms n).filter fun σ ↦ σ.blockStandardize (n - m) m (by omega) = Q
  else ∅

theorem suffixAltSet_def {m : ℕ} (Q : Perm (Fin m)) (n : ℕ) :
    suffixAltSet Q n =
      if h : m ≤ n then
        (Perm.upDownPerms n).filter fun σ ↦ σ.blockStandardize (n - m) m (by omega) = Q
      else ∅ := (rfl)

@[simp, grind =]
theorem suffixAltSet_of_lt {m n : ℕ} (Q : Perm (Fin m)) (h : n < m) :
    suffixAltSet Q n = ∅ := by
  rw [suffixAltSet_def]
  split_ifs
  · omega
  · rfl

@[simp, grind =]
theorem mem_suffixAltSet_iff {m n : ℕ} {Q : Perm (Fin m)} {σ : Perm (Fin n)} :
    σ ∈ suffixAltSet Q n ↔
      ∃ h : m ≤ n, σ.IsUpDown ∧ σ.blockStandardize (n - m) m (by omega) = Q := by
  rw [suffixAltSet_def]
  split_ifs with h
  · simp only [Finset.mem_filter, Perm.mem_upDownPerms_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨h', _⟩
    exact h h'

theorem mem_suffixAltSet_iff_of_le {m n : ℕ} (h : m ≤ n) {Q : Perm (Fin m)}
    {σ : Perm (Fin n)} :
    σ ∈ suffixAltSet Q n ↔ σ.IsUpDown ∧ σ.blockStandardize (n - m) m (by omega) = Q := by
  simp [h]

/-- The set $A^P_Q(n)$ of up-down permutations `σ ∈ upDownPerms n` whose length-`k` prefix
standardizes to `P` and whose length-`m` suffix standardizes to `Q` (empty when `n < k` or
`n < m`). -/
def prefixSuffixAltSet {k m : ℕ} (P : Perm (Fin k)) (Q : Perm (Fin m)) (n : ℕ) :
    Finset (Perm (Fin n)) :=
  if h : k ≤ n ∧ m ≤ n then
    (Perm.upDownPerms n).filter fun σ ↦
      σ.blockStandardize 0 k (by omega) = P ∧ σ.blockStandardize (n - m) m (by omega) = Q
  else ∅

theorem prefixSuffixAltSet_def {k m : ℕ} (P : Perm (Fin k)) (Q : Perm (Fin m)) (n : ℕ) :
    prefixSuffixAltSet P Q n =
      if h : k ≤ n ∧ m ≤ n then
        (Perm.upDownPerms n).filter fun σ ↦
          σ.blockStandardize 0 k (by omega) = P ∧ σ.blockStandardize (n - m) m (by omega) = Q
      else ∅ := (rfl)

@[simp, grind =]
theorem mem_prefixSuffixAltSet_iff {k m n : ℕ} {P : Perm (Fin k)} {Q : Perm (Fin m)}
    {σ : Perm (Fin n)} :
    σ ∈ prefixSuffixAltSet P Q n ↔
      ∃ (hk : k ≤ n) (hm : m ≤ n),
        σ.IsUpDown ∧
        σ.blockStandardize 0 k (by omega) = P ∧
        σ.blockStandardize (n - m) m (by omega) = Q := by
  rw [prefixSuffixAltSet_def]
  split_ifs with h
  · simp only [Finset.mem_filter, Perm.mem_upDownPerms_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h.1, h.2, h1, h2, h3⟩, fun ⟨_, _, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨hk, hm, _⟩
    exact h ⟨hk, hm⟩

theorem mem_prefixSuffixAltSet_iff_of_le {k m n : ℕ} (hk : k ≤ n) (hm : m ≤ n)
    {P : Perm (Fin k)} {Q : Perm (Fin m)} {σ : Perm (Fin n)} :
    σ ∈ prefixSuffixAltSet P Q n ↔
      σ.IsUpDown ∧
      σ.blockStandardize 0 k (by omega) = P ∧
      σ.blockStandardize (n - m) m (by omega) = Q := by
  simp [hk, hm]

/-! ### Value-gap sets from Section 2 -/

/-- The set $A^{\sigma_1 - \sigma_3 \ge 2}(n)$ (0-indexed: `(σ 2 : ℕ) + 2 ≤ σ 0`) for `n ≥ 3`. -/
def prefixGap231Set (n : ℕ) : Finset (Perm (Fin n)) :=
  if h : 3 ≤ n then
    (Perm.upDownPerms n).filter fun σ ↦ (σ ⟨2, by omega⟩).val + 2 ≤ (σ ⟨0, by omega⟩).val
  else ∅

theorem prefixGap231Set_def (n : ℕ) :
    prefixGap231Set n =
      if h : 3 ≤ n then
        (Perm.upDownPerms n).filter fun σ ↦ (σ ⟨2, by omega⟩).val + 2 ≤ (σ ⟨0, by omega⟩).val
      else ∅ := (rfl)

@[simp, grind =]
theorem mem_prefixGap231Set_iff {n : ℕ} {σ : Perm (Fin n)} :
    σ ∈ prefixGap231Set n ↔
      ∃ h : 3 ≤ n, σ.IsUpDown ∧ (σ ⟨2, by omega⟩).val + 2 ≤ (σ ⟨0, by omega⟩).val := by
  rw [prefixGap231Set_def]
  split_ifs with h
  · simp only [Finset.mem_filter, Perm.mem_upDownPerms_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨h', _⟩
    exact h h'

/-- The set $A^{\sigma_3 - \sigma_1 \ge 2}(n)$ (0-indexed: `(σ 0 : ℕ) + 2 ≤ σ 2`) for `n ≥ 3`. -/
def prefixGap132Set (n : ℕ) : Finset (Perm (Fin n)) :=
  if h : 3 ≤ n then
    (Perm.upDownPerms n).filter fun σ ↦ (σ ⟨0, by omega⟩).val + 2 ≤ (σ ⟨2, by omega⟩).val
  else ∅

theorem prefixGap132Set_def (n : ℕ) :
    prefixGap132Set n =
      if h : 3 ≤ n then
        (Perm.upDownPerms n).filter fun σ ↦ (σ ⟨0, by omega⟩).val + 2 ≤ (σ ⟨2, by omega⟩).val
      else ∅ := (rfl)

@[simp, grind =]
theorem mem_prefixGap132Set_iff {n : ℕ} {σ : Perm (Fin n)} :
    σ ∈ prefixGap132Set n ↔
      ∃ h : 3 ≤ n, σ.IsUpDown ∧ (σ ⟨0, by omega⟩).val + 2 ≤ (σ ⟨2, by omega⟩).val := by
  rw [prefixGap132Set_def]
  split_ifs with h
  · simp only [Finset.mem_filter, Perm.mem_upDownPerms_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨h', _⟩
    exact h h'

/-- The set $A^{\sigma_2 > \sigma_3 + 1 > \sigma_1 + 1}(n)$ (`n ≥ 3`). -/
def prefixMidGap132Set (n : ℕ) : Finset (Perm (Fin n)) :=
  if h : 3 ≤ n then
    (Perm.upDownPerms n).filter fun σ ↦
      (σ ⟨0, by omega⟩).val + 1 < (σ ⟨2, by omega⟩).val + 1 ∧
        (σ ⟨2, by omega⟩).val + 1 < (σ ⟨1, by omega⟩).val
  else ∅

theorem prefixMidGap132Set_def (n : ℕ) :
    prefixMidGap132Set n =
      if h : 3 ≤ n then
        (Perm.upDownPerms n).filter fun σ ↦
          (σ ⟨0, by omega⟩).val + 1 < (σ ⟨2, by omega⟩).val + 1 ∧
            (σ ⟨2, by omega⟩).val + 1 < (σ ⟨1, by omega⟩).val
      else ∅ := (rfl)

@[simp, grind =]
theorem mem_prefixMidGap132Set_iff {n : ℕ} {σ : Perm (Fin n)} :
    σ ∈ prefixMidGap132Set n ↔
      ∃ h : 3 ≤ n, σ.IsUpDown ∧
        (σ ⟨0, by omega⟩).val + 1 < (σ ⟨2, by omega⟩).val + 1 ∧
        (σ ⟨2, by omega⟩).val + 1 < (σ ⟨1, by omega⟩).val := by
  rw [prefixMidGap132Set_def]
  split_ifs with h
  · simp only [Finset.mem_filter, Perm.mem_upDownPerms_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨h', _⟩
    exact h h'

/-- The set $A^{\sigma_2 > \sigma_1 + 1 > \sigma_3 + 1}(n)$ (`n ≥ 3`). -/
def prefixMidGap231Set (n : ℕ) : Finset (Perm (Fin n)) :=
  if h : 3 ≤ n then
    (Perm.upDownPerms n).filter fun σ ↦
      (σ ⟨2, by omega⟩).val + 1 < (σ ⟨0, by omega⟩).val + 1 ∧
        (σ ⟨0, by omega⟩).val + 1 < (σ ⟨1, by omega⟩).val
  else ∅

theorem prefixMidGap231Set_def (n : ℕ) :
    prefixMidGap231Set n =
      if h : 3 ≤ n then
        (Perm.upDownPerms n).filter fun σ ↦
          (σ ⟨2, by omega⟩).val + 1 < (σ ⟨0, by omega⟩).val + 1 ∧
            (σ ⟨0, by omega⟩).val + 1 < (σ ⟨1, by omega⟩).val
      else ∅ := (rfl)

@[simp, grind =]
theorem mem_prefixMidGap231Set_iff {n : ℕ} {σ : Perm (Fin n)} :
    σ ∈ prefixMidGap231Set n ↔
      ∃ h : 3 ≤ n, σ.IsUpDown ∧
        (σ ⟨2, by omega⟩).val + 1 < (σ ⟨0, by omega⟩).val + 1 ∧
        (σ ⟨0, by omega⟩).val + 1 < (σ ⟨1, by omega⟩).val := by
  rw [prefixMidGap231Set_def]
  split_ifs with h
  · simp only [Finset.mem_filter, Perm.mem_upDownPerms_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨h', _⟩
    exact h h'

/-- The set $A^{\sigma_2 > \max\{\sigma_1, \sigma_3\} + 1}(n)$ (`n ≥ 3`). -/
def prefixMidGapMaxSet (n : ℕ) : Finset (Perm (Fin n)) :=
  if h : 3 ≤ n then
    (Perm.upDownPerms n).filter fun σ ↦
      max (σ ⟨0, by omega⟩).val (σ ⟨2, by omega⟩).val + 1 < (σ ⟨1, by omega⟩).val
  else ∅

theorem prefixMidGapMaxSet_def (n : ℕ) :
    prefixMidGapMaxSet n =
      if h : 3 ≤ n then
        (Perm.upDownPerms n).filter fun σ ↦
          max (σ ⟨0, by omega⟩).val (σ ⟨2, by omega⟩).val + 1 < (σ ⟨1, by omega⟩).val
      else ∅ := (rfl)

@[simp, grind =]
theorem mem_prefixMidGapMaxSet_iff {n : ℕ} {σ : Perm (Fin n)} :
    σ ∈ prefixMidGapMaxSet n ↔
      ∃ h : 3 ≤ n, σ.IsUpDown ∧
        max (σ ⟨0, by omega⟩).val (σ ⟨2, by omega⟩).val + 1 < (σ ⟨1, by omega⟩).val := by
  rw [prefixMidGapMaxSet_def]
  split_ifs with h
  · simp only [Finset.mem_filter, Perm.mem_upDownPerms_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨h', _⟩
    exact h h'

theorem prefixMidGapMaxSet_eq_union (n : ℕ) :
    prefixMidGapMaxSet n = prefixMidGap132Set n ∪ prefixMidGap231Set n := by
  ext σ
  simp only [mem_prefixMidGapMaxSet_iff, Finset.mem_union, mem_prefixMidGap132Set_iff,
    mem_prefixMidGap231Set_iff]
  constructor
  · rintro ⟨h, hud, hmax⟩
    have h02 : σ ⟨0, by omega⟩ ≠ σ ⟨2, by omega⟩ := fun heq ↦ by
      have hv := congrArg Fin.val (σ.injective heq)
      dsimp only at hv
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h02) with hlt | hgt
    · left; refine ⟨h, hud, by omega, by omega⟩
    · right; refine ⟨h, hud, by omega, by omega⟩
  · rintro (⟨h, hud, h1, h2⟩ | ⟨h, hud, h1, h2⟩) <;> refine ⟨h, hud, by omega⟩

theorem disjoint_prefixMidGap132Set_prefixMidGap231Set (n : ℕ) :
    Disjoint (prefixMidGap132Set n) (prefixMidGap231Set n) := by
  rw [Finset.disjoint_left]
  intro σ h1 h2
  rw [mem_prefixMidGap132Set_iff] at h1
  rw [mem_prefixMidGap231Set_iff] at h2
  rcases h1 with ⟨_, _, h1a, _⟩
  rcases h2 with ⟨_, _, h2a, _⟩
  omega

/-! ### Explicit small patterns in `A_3` and `A_4` -/

/-- Pattern `231` as `Equiv.Perm (Fin 3)` (reusing `PatternPerm.perm231`). -/
def pat231 : Perm (Fin 3) := PatternPerm.perm231.perm

/-- Pattern `132` as `Equiv.Perm (Fin 3)` (reusing `PatternPerm.perm132`). -/
def pat132 : Perm (Fin 3) := PatternPerm.perm132.perm

/-- Pattern `1324` as `Equiv.Perm (Fin 4)`. -/
def pat1324 : Perm (Fin 4) :=
  (PatternPerm.ofList [1, 3, 2, 4] (by decide) (by decide) (by decide)).perm

/-- Pattern `1423` as `Equiv.Perm (Fin 4)`. -/
def pat1423 : Perm (Fin 4) :=
  (PatternPerm.ofList [1, 4, 2, 3] (by decide) (by decide) (by decide)).perm

/-- Pattern `2314` as `Equiv.Perm (Fin 4)`. -/
def pat2314 : Perm (Fin 4) :=
  (PatternPerm.ofList [2, 3, 1, 4] (by decide) (by decide) (by decide)).perm

/-- Pattern `2413` as `Equiv.Perm (Fin 4)`. -/
def pat2413 : Perm (Fin 4) :=
  (PatternPerm.ofList [2, 4, 1, 3] (by decide) (by decide) (by decide)).perm

/-- Pattern `3412` as `Equiv.Perm (Fin 4)` (reusing `PatternPerm.perm3412`). -/
def pat3412 : Perm (Fin 4) := PatternPerm.perm3412.perm

theorem pat231_def : pat231 = PatternPerm.perm231.perm := (rfl)
theorem pat132_def : pat132 = PatternPerm.perm132.perm := (rfl)
theorem pat1324_def :
    pat1324 = (PatternPerm.ofList [1, 3, 2, 4] (by decide) (by decide) (by decide)).perm := (rfl)
theorem pat1423_def :
    pat1423 = (PatternPerm.ofList [1, 4, 2, 3] (by decide) (by decide) (by decide)).perm := (rfl)
theorem pat2314_def :
    pat2314 = (PatternPerm.ofList [2, 3, 1, 4] (by decide) (by decide) (by decide)).perm := (rfl)
theorem pat2413_def :
    pat2413 = (PatternPerm.ofList [2, 4, 1, 3] (by decide) (by decide) (by decide)).perm := (rfl)
theorem pat3412_def : pat3412 = PatternPerm.perm3412.perm := (rfl)

@[simp, grind =] theorem pat231_apply (i : Fin 3) :
    (pat231 i).val = ([1, 2, 0] : List ℕ)[i.val] := by
  fin_cases i <;> exact PatternPerm.val_perm_perm231 _

@[simp, grind =] theorem pat132_apply (i : Fin 3) :
    (pat132 i).val = ([0, 2, 1] : List ℕ)[i.val] := by
  fin_cases i <;> exact PatternPerm.val_perm_perm132 _

@[simp, grind =] theorem pat1324_apply (i : Fin 4) :
    (pat1324 i).val = ([0, 2, 1, 3] : List ℕ)[i.val] := by
  fin_cases i <;> rfl

@[simp, grind =] theorem pat1423_apply (i : Fin 4) :
    (pat1423 i).val = ([0, 3, 1, 2] : List ℕ)[i.val] := by
  fin_cases i <;> rfl

@[simp, grind =] theorem pat2314_apply (i : Fin 4) :
    (pat2314 i).val = ([1, 2, 0, 3] : List ℕ)[i.val] := by
  fin_cases i <;> rfl

@[simp, grind =] theorem pat2413_apply (i : Fin 4) :
    (pat2413 i).val = ([1, 3, 0, 2] : List ℕ)[i.val] := by
  fin_cases i <;> rfl

@[simp, grind =] theorem pat3412_apply (i : Fin 4) :
    (pat3412 i).val = ([2, 3, 0, 1] : List ℕ)[i.val] := by
  fin_cases i <;> exact PatternPerm.val_perm_perm3412 _

/-- The 5 up-down permutations in `Perm (Fin 4)` are `pat1324`, `pat1423`, `pat2314`,
`pat2413`, and `pat3412`. -/
theorem upDownPerms_four_eq :
    Perm.upDownPerms 4 = {pat1324, pat1423, pat2314, pat2413, pat3412} := by
  let _ := Perm.instDecidablePredIsUpDown 4
  decide

theorem pat1324_mem_upDownPerms : pat1324 ∈ Perm.upDownPerms 4 := by
  rw [upDownPerms_four_eq]; simp
theorem pat1423_mem_upDownPerms : pat1423 ∈ Perm.upDownPerms 4 := by
  rw [upDownPerms_four_eq]; simp
theorem pat2314_mem_upDownPerms : pat2314 ∈ Perm.upDownPerms 4 := by
  rw [upDownPerms_four_eq]; simp
theorem pat2413_mem_upDownPerms : pat2413 ∈ Perm.upDownPerms 4 := by
  rw [upDownPerms_four_eq]; simp
theorem pat3412_mem_upDownPerms : pat3412 ∈ Perm.upDownPerms 4 := by
  rw [upDownPerms_four_eq]; simp

/-- The 2 up-down permutations in `Perm (Fin 3)` are `pat132` and `pat231`. -/
theorem upDownPerms_three_eq : Perm.upDownPerms 3 = {pat132, pat231} := by
  let _ := Perm.instDecidablePredIsUpDown 3
  decide

theorem pat231_mem_upDownPerms : pat231 ∈ Perm.upDownPerms 3 := by
  rw [upDownPerms_three_eq]; simp
theorem pat132_mem_upDownPerms : pat132 ∈ Perm.upDownPerms 3 := by
  rw [upDownPerms_three_eq]; simp

/-! ### Value-comparison characterizations of prefix patterns -/

theorem blockStandardize_zero_three_eq_pat231_iff {n : ℕ} (hn : 3 ≤ n) (σ : Perm (Fin n)) :
    σ.blockStandardize 0 3 (by omega) = pat231 ↔
      σ ⟨2, by omega⟩ < σ ⟨0, by omega⟩ ∧ σ ⟨0, by omega⟩ < σ ⟨1, by omega⟩ := by
  constructor
  · intro h
    have hlt (i j : Fin 3) :
        σ ⟨i.val, by omega⟩ < σ ⟨j.val, by omega⟩ ↔ pat231 i < pat231 j := by
      simpa [h] using (Perm.blockStandardize_lt_iff σ 0 3 (by omega) i j).symm
    exact ⟨(hlt 2 0).mpr (by simp [Fin.lt_def]), (hlt 0 1).mpr (by simp [Fin.lt_def])⟩
  · intro ⟨h20, h01⟩
    symm
    refine Perm.standardize_eq_of_isOrderIsomorphic _ fun i j ↦ ?_
    have h20' : (σ ⟨2, by omega⟩).val < (σ ⟨0, by omega⟩).val := h20
    have h01' : (σ ⟨0, by omega⟩).val < (σ ⟨1, by omega⟩).val := h01
    simp only [Nat.zero_add]
    fin_cases i <;> fin_cases j <;>
      simp only [pat231_apply, List.getElem_cons_zero, List.getElem_cons_succ, Fin.lt_def] <;>
      constructor <;> intro <;> omega

theorem blockStandardize_zero_three_eq_pat132_iff {n : ℕ} (hn : 3 ≤ n) (σ : Perm (Fin n)) :
    σ.blockStandardize 0 3 (by omega) = pat132 ↔
      σ ⟨0, by omega⟩ < σ ⟨2, by omega⟩ ∧ σ ⟨2, by omega⟩ < σ ⟨1, by omega⟩ := by
  constructor
  · intro h
    have hlt (i j : Fin 3) :
        σ ⟨i.val, by omega⟩ < σ ⟨j.val, by omega⟩ ↔ pat132 i < pat132 j := by
      simpa [h] using (Perm.blockStandardize_lt_iff σ 0 3 (by omega) i j).symm
    exact ⟨(hlt 0 2).mpr (by simp [Fin.lt_def]), (hlt 2 1).mpr (by simp [Fin.lt_def])⟩
  · intro ⟨h02, h21⟩
    symm
    refine Perm.standardize_eq_of_isOrderIsomorphic _ fun i j ↦ ?_
    have h02' : (σ ⟨0, by omega⟩).val < (σ ⟨2, by omega⟩).val := h02
    have h21' : (σ ⟨2, by omega⟩).val < (σ ⟨1, by omega⟩).val := h21
    simp only [Nat.zero_add]
    fin_cases i <;> fin_cases j <;>
      simp only [pat132_apply, List.getElem_cons_zero, List.getElem_cons_succ, Fin.lt_def] <;>
      constructor <;> intro <;> omega

theorem blockStandardize_zero_four_eq_pat1324_iff {n : ℕ} (hn : 4 ≤ n) (σ : Perm (Fin n)) :
    σ.blockStandardize 0 4 (by omega) = pat1324 ↔
      σ ⟨0, by omega⟩ < σ ⟨2, by omega⟩ ∧
      σ ⟨2, by omega⟩ < σ ⟨1, by omega⟩ ∧
      σ ⟨1, by omega⟩ < σ ⟨3, by omega⟩ := by
  constructor
  · intro h
    have hlt (i j : Fin 4) :
        σ ⟨i.val, by omega⟩ < σ ⟨j.val, by omega⟩ ↔ pat1324 i < pat1324 j := by
      simpa [h] using (Perm.blockStandardize_lt_iff σ 0 4 (by omega) i j).symm
    exact ⟨(hlt 0 2).mpr (by simp [Fin.lt_def]), (hlt 2 1).mpr (by simp [Fin.lt_def]),
      (hlt 1 3).mpr (by simp [Fin.lt_def])⟩
  · intro ⟨h02, h21, h13⟩
    symm
    refine Perm.standardize_eq_of_isOrderIsomorphic _ fun i j ↦ ?_
    have h02' : (σ ⟨0, by omega⟩).val < (σ ⟨2, by omega⟩).val := h02
    have h21' : (σ ⟨2, by omega⟩).val < (σ ⟨1, by omega⟩).val := h21
    have h13' : (σ ⟨1, by omega⟩).val < (σ ⟨3, by omega⟩).val := h13
    simp only [Nat.zero_add]
    fin_cases i <;> fin_cases j <;>
      simp only [pat1324_apply, List.getElem_cons_zero, List.getElem_cons_succ, Fin.lt_def] <;>
      constructor <;> intro <;> omega

theorem blockStandardize_zero_four_eq_pat1423_iff {n : ℕ} (hn : 4 ≤ n) (σ : Perm (Fin n)) :
    σ.blockStandardize 0 4 (by omega) = pat1423 ↔
      σ ⟨0, by omega⟩ < σ ⟨2, by omega⟩ ∧
      σ ⟨2, by omega⟩ < σ ⟨3, by omega⟩ ∧
      σ ⟨3, by omega⟩ < σ ⟨1, by omega⟩ := by
  constructor
  · intro h
    have hlt (i j : Fin 4) :
        σ ⟨i.val, by omega⟩ < σ ⟨j.val, by omega⟩ ↔ pat1423 i < pat1423 j := by
      simpa [h] using (Perm.blockStandardize_lt_iff σ 0 4 (by omega) i j).symm
    exact ⟨(hlt 0 2).mpr (by simp [Fin.lt_def]), (hlt 2 3).mpr (by simp [Fin.lt_def]),
      (hlt 3 1).mpr (by simp [Fin.lt_def])⟩
  · intro ⟨h02, h23, h31⟩
    symm
    refine Perm.standardize_eq_of_isOrderIsomorphic _ fun i j ↦ ?_
    have h02' : (σ ⟨0, by omega⟩).val < (σ ⟨2, by omega⟩).val := h02
    have h23' : (σ ⟨2, by omega⟩).val < (σ ⟨3, by omega⟩).val := h23
    have h31' : (σ ⟨3, by omega⟩).val < (σ ⟨1, by omega⟩).val := h31
    simp only [Nat.zero_add]
    fin_cases i <;> fin_cases j <;>
      simp only [pat1423_apply, List.getElem_cons_zero, List.getElem_cons_succ, Fin.lt_def] <;>
      constructor <;> intro <;> omega

theorem blockStandardize_zero_four_eq_pat2314_iff {n : ℕ} (hn : 4 ≤ n) (σ : Perm (Fin n)) :
    σ.blockStandardize 0 4 (by omega) = pat2314 ↔
      σ ⟨2, by omega⟩ < σ ⟨0, by omega⟩ ∧
      σ ⟨0, by omega⟩ < σ ⟨1, by omega⟩ ∧
      σ ⟨1, by omega⟩ < σ ⟨3, by omega⟩ := by
  constructor
  · intro h
    have hlt (i j : Fin 4) :
        σ ⟨i.val, by omega⟩ < σ ⟨j.val, by omega⟩ ↔ pat2314 i < pat2314 j := by
      simpa [h] using (Perm.blockStandardize_lt_iff σ 0 4 (by omega) i j).symm
    exact ⟨(hlt 2 0).mpr (by simp [Fin.lt_def]), (hlt 0 1).mpr (by simp [Fin.lt_def]),
      (hlt 1 3).mpr (by simp [Fin.lt_def])⟩
  · intro ⟨h20, h01, h13⟩
    symm
    refine Perm.standardize_eq_of_isOrderIsomorphic _ fun i j ↦ ?_
    have h20' : (σ ⟨2, by omega⟩).val < (σ ⟨0, by omega⟩).val := h20
    have h01' : (σ ⟨0, by omega⟩).val < (σ ⟨1, by omega⟩).val := h01
    have h13' : (σ ⟨1, by omega⟩).val < (σ ⟨3, by omega⟩).val := h13
    simp only [Nat.zero_add]
    fin_cases i <;> fin_cases j <;>
      simp only [pat2314_apply, List.getElem_cons_zero, List.getElem_cons_succ, Fin.lt_def] <;>
      constructor <;> intro <;> omega

theorem blockStandardize_zero_four_eq_pat2413_iff {n : ℕ} (hn : 4 ≤ n) (σ : Perm (Fin n)) :
    σ.blockStandardize 0 4 (by omega) = pat2413 ↔
      σ ⟨2, by omega⟩ < σ ⟨0, by omega⟩ ∧
      σ ⟨0, by omega⟩ < σ ⟨3, by omega⟩ ∧
      σ ⟨3, by omega⟩ < σ ⟨1, by omega⟩ := by
  constructor
  · intro h
    have hlt (i j : Fin 4) :
        σ ⟨i.val, by omega⟩ < σ ⟨j.val, by omega⟩ ↔ pat2413 i < pat2413 j := by
      simpa [h] using (Perm.blockStandardize_lt_iff σ 0 4 (by omega) i j).symm
    exact ⟨(hlt 2 0).mpr (by simp [Fin.lt_def]), (hlt 0 3).mpr (by simp [Fin.lt_def]),
      (hlt 3 1).mpr (by simp [Fin.lt_def])⟩
  · intro ⟨h20, h03, h31⟩
    symm
    refine Perm.standardize_eq_of_isOrderIsomorphic _ fun i j ↦ ?_
    have h20' : (σ ⟨2, by omega⟩).val < (σ ⟨0, by omega⟩).val := h20
    have h03' : (σ ⟨0, by omega⟩).val < (σ ⟨3, by omega⟩).val := h03
    have h31' : (σ ⟨3, by omega⟩).val < (σ ⟨1, by omega⟩).val := h31
    simp only [Nat.zero_add]
    fin_cases i <;> fin_cases j <;>
      simp only [pat2413_apply, List.getElem_cons_zero, List.getElem_cons_succ, Fin.lt_def] <;>
      constructor <;> intro <;> omega

theorem blockStandardize_zero_four_eq_pat3412_iff {n : ℕ} (hn : 4 ≤ n) (σ : Perm (Fin n)) :
    σ.blockStandardize 0 4 (by omega) = pat3412 ↔
      σ ⟨2, by omega⟩ < σ ⟨3, by omega⟩ ∧
      σ ⟨3, by omega⟩ < σ ⟨0, by omega⟩ ∧
      σ ⟨0, by omega⟩ < σ ⟨1, by omega⟩ := by
  constructor
  · intro h
    have hlt (i j : Fin 4) :
        σ ⟨i.val, by omega⟩ < σ ⟨j.val, by omega⟩ ↔ pat3412 i < pat3412 j := by
      simpa [h] using (Perm.blockStandardize_lt_iff σ 0 4 (by omega) i j).symm
    exact ⟨(hlt 2 3).mpr (by simp [Fin.lt_def]), (hlt 3 0).mpr (by simp [Fin.lt_def]),
      (hlt 0 1).mpr (by simp [Fin.lt_def])⟩
  · intro ⟨h23, h30, h01⟩
    symm
    refine Perm.standardize_eq_of_isOrderIsomorphic _ fun i j ↦ ?_
    have h23' : (σ ⟨2, by omega⟩).val < (σ ⟨3, by omega⟩).val := h23
    have h30' : (σ ⟨3, by omega⟩).val < (σ ⟨0, by omega⟩).val := h30
    have h01' : (σ ⟨0, by omega⟩).val < (σ ⟨1, by omega⟩).val := h01
    simp only [Nat.zero_add]
    fin_cases i <;> fin_cases j <;>
      simp only [pat3412_apply, List.getElem_cons_zero, List.getElem_cons_succ, Fin.lt_def] <;>
      constructor <;> intro <;> omega

/-! ### Complement duality (reverse-complement) -/

/-- The paper's complement operation `σ ↦ (n+1-σ_n, ..., n+1-σ_1)` on `Perm (Fin n)`, realized
by `Fin.revPerm * σ * Fin.revPerm`. -/
def paperComplement {n : ℕ} (σ : Perm (Fin n)) : Perm (Fin n) :=
  Fin.revPerm * σ * Fin.revPerm

theorem paperComplement_def {n : ℕ} (σ : Perm (Fin n)) :
    paperComplement σ = Fin.revPerm * σ * Fin.revPerm := (rfl)

@[simp, grind =]
theorem paperComplement_apply {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    paperComplement σ i = Fin.rev (σ (Fin.rev i)) := by
  simp [paperComplement_def, Perm.mul_apply]

@[simp, grind =]
theorem paperComplement_paperComplement {n : ℕ} (σ : Perm (Fin n)) :
    paperComplement (paperComplement σ) = σ := by
  ext i
  simp

theorem paperComplement_injective (n : ℕ) : Function.Injective (@paperComplement n) :=
  fun _ _ h ↦ by simpa using congrArg paperComplement h

@[simp] theorem paperComplement_pat1324 : paperComplement pat1324 = pat1324 := by decide
@[simp] theorem paperComplement_pat1423 : paperComplement pat1423 = pat2314 := by decide
@[simp] theorem paperComplement_pat2314 : paperComplement pat2314 = pat1423 := by decide
@[simp] theorem paperComplement_pat2413 : paperComplement pat2413 = pat2413 := by decide
@[simp] theorem paperComplement_pat3412 : paperComplement pat3412 = pat3412 := by decide

theorem isUpDown_paperComplement_iff {n : ℕ} (hn : Even n) (σ : Perm (Fin n)) :
    (paperComplement σ).IsUpDown ↔ σ.IsUpDown := by
  obtain ⟨m, rfl⟩ := hn
  have heq : m + m = 2 * m := by omega
  rw [Perm.isUpDown_iff, Perm.isUpDown_iff]
  constructor
  · intro h j hj
    have hj' : 2 * m - 2 - j + 1 < m + m := by omega
    have h1 := h (2 * m - 2 - j) hj'
    have hpar : Even (2 * m - 2 - j) ↔ Even j := by
      have : 2 * m - 2 - j + j = 2 * (m - 1) := by omega
      have hadd := congrArg Even this
      rw [Nat.even_add] at hadd
      have h2m : Even (2 * (m - 1)) := even_two_mul (m - 1)
      tauto
    have ha : Fin.rev (⟨2 * m - 2 - j, by omega⟩ : Fin (m + m)) = ⟨j + 1, hj⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have hb : Fin.rev (⟨2 * m - 2 - j + 1, hj'⟩ : Fin (m + m)) = ⟨j, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    by_cases he : Even j
    · rw [ite_eq_left (hpar.mpr he), paperComplement_apply, paperComplement_apply,
        ha, hb, Fin.rev_lt_rev] at h1
      simpa [he] using h1
    · rw [ite_eq_right (by rwa [hpar]), paperComplement_apply, paperComplement_apply,
        ha, hb, Fin.rev_lt_rev] at h1
      simpa [he] using h1
  · intro h j hj
    have hj' : 2 * m - 2 - j + 1 < m + m := by omega
    have h1 := h (2 * m - 2 - j) hj'
    have hpar : Even (2 * m - 2 - j) ↔ Even j := by
      have : 2 * m - 2 - j + j = 2 * (m - 1) := by omega
      have hadd := congrArg Even this
      rw [Nat.even_add] at hadd
      have h2m : Even (2 * (m - 1)) := even_two_mul (m - 1)
      tauto
    have ha : Fin.rev (⟨j, by omega⟩ : Fin (m + m)) = ⟨2 * m - 2 - j + 1, hj'⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    have hb : Fin.rev (⟨j + 1, hj⟩ : Fin (m + m)) = ⟨2 * m - 2 - j, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    by_cases he : Even j
    · rw [ite_eq_left (hpar.mpr he)] at h1
      rw [ite_eq_left he, paperComplement_apply, paperComplement_apply, ha, hb, Fin.rev_lt_rev]
      exact h1
    · rw [ite_eq_right (by rwa [hpar])] at h1
      rw [ite_eq_right he, paperComplement_apply, paperComplement_apply, ha, hb, Fin.rev_lt_rev]
      exact h1

theorem blockStandardize_zero_paperComplement {n k : ℕ} (hk : k ≤ n) (σ : Perm (Fin n)) :
    (paperComplement σ).blockStandardize 0 k (by omega) =
      paperComplement (σ.blockStandardize (n - k) k (by omega)) := by
  symm
  refine Perm.standardize_eq_of_isOrderIsomorphic _ fun i j ↦ ?_
  rw [paperComplement_apply, paperComplement_apply, Fin.rev_lt_rev,
    Perm.blockStandardize_lt_iff]
  have ha : (⟨n - k + (Fin.rev j).val, by omega⟩ : Fin n) =
      Fin.rev ⟨j.val, by omega⟩ := Fin.ext (by simp only [Fin.val_rev]; omega)
  have hb : (⟨n - k + (Fin.rev i).val, by omega⟩ : Fin n) =
      Fin.rev ⟨i.val, by omega⟩ := Fin.ext (by simp only [Fin.val_rev]; omega)
  rw [ha, hb, ← Fin.rev_lt_rev]
  simp only [paperComplement_apply, Nat.zero_add]

theorem blockStandardize_suffix_paperComplement {n k : ℕ} (hk : k ≤ n) (σ : Perm (Fin n)) :
    (paperComplement σ).blockStandardize (n - k) k (by omega) =
      paperComplement (σ.blockStandardize 0 k (by omega)) := by
  have h := blockStandardize_zero_paperComplement hk (paperComplement σ)
  rw [paperComplement_paperComplement] at h
  have h2 := congrArg paperComplement h.symm
  rwa [paperComplement_paperComplement] at h2

/-- Complement duality on even-length alternating permutations:
`|A^P_Q(2n)| = |A^{Q^c}_{P^c}(2n)|`. -/
theorem card_prefixSuffixAltSet_paperComplement {k m n : ℕ} (P : Perm (Fin k))
    (Q : Perm (Fin m)) :
    (prefixSuffixAltSet P Q (2 * n)).card =
      (prefixSuffixAltSet (paperComplement Q) (paperComplement P) (2 * n)).card := by
  refine Finset.card_bij (fun σ _ ↦ paperComplement σ) ?_
    (fun _ _ _ _ h ↦ paperComplement_injective (2 * n) h) ?_
  · intro σ hσ
    rw [mem_prefixSuffixAltSet_iff] at hσ ⊢
    rcases hσ with ⟨hk, hm, hud, hP, hQ⟩
    refine ⟨hm, hk, (isUpDown_paperComplement_iff (even_two_mul n) σ).mpr hud, ?_, ?_⟩
    · rw [blockStandardize_zero_paperComplement hm, hQ]
    · rw [blockStandardize_suffix_paperComplement hk, hP]
  · intro τ hτ
    rw [mem_prefixSuffixAltSet_iff] at hτ
    rcases hτ with ⟨hm, hk, hud, hQc, hPc⟩
    refine ⟨paperComplement τ, mem_prefixSuffixAltSet_iff.mpr ⟨hk, hm, ?_, ?_, ?_⟩,
      paperComplement_paperComplement τ⟩
    · exact (isUpDown_paperComplement_iff (even_two_mul n) τ).mpr hud
    · rw [blockStandardize_zero_paperComplement hk, hPc, paperComplement_paperComplement]
    · rw [blockStandardize_suffix_paperComplement hm, hQc, paperComplement_paperComplement]

/-- Single-pattern complement duality on even lengths: `|A^P(2n)| = |A_{P^c}(2n)|`. -/
theorem card_prefixAltSet_eq_card_suffixAltSet_paperComplement {k : ℕ} (P : Perm (Fin k))
    (n : ℕ) :
    (prefixAltSet P (2 * n)).card = (suffixAltSet (paperComplement P) (2 * n)).card := by
  refine Finset.card_bij (fun σ _ ↦ paperComplement σ) ?_
    (fun _ _ _ _ h ↦ paperComplement_injective (2 * n) h) ?_
  · intro σ hσ
    rw [mem_prefixAltSet_iff] at hσ
    rw [mem_suffixAltSet_iff]
    rcases hσ with ⟨hk, hud, hP⟩
    refine ⟨hk, (isUpDown_paperComplement_iff (even_two_mul n) σ).mpr hud, ?_⟩
    rw [blockStandardize_suffix_paperComplement hk, hP]
  · intro τ hτ
    rw [mem_suffixAltSet_iff] at hτ
    rcases hτ with ⟨hk, hud, hPc⟩
    refine ⟨paperComplement τ, mem_prefixAltSet_iff.mpr ⟨hk, ?_, ?_⟩,
      paperComplement_paperComplement τ⟩
    · exact (isUpDown_paperComplement_iff (even_two_mul n) τ).mpr hud
    · rw [blockStandardize_zero_paperComplement hk, hPc, paperComplement_paperComplement]

end Papers.arxiv_2502_10727
