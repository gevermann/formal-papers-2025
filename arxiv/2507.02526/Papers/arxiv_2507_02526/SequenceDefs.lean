module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New
   orientable sequences", arXiv:2507.02526, https://arxiv.org/abs/2507.02526, DOI:
   https://doi.org/10.1007/s00236-026-00528-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2507_02526.WordDefs
import Mathlib.Tactic.Ring

/-!
# Periodic, Window, De Bruijn, and Orientable Sequences

Bi-infinite sequence definitions and properties for $k$-ary orientable sequences of order $n$
(`arXiv:2507.02526v1`, Chris J. Mitchell and Peter R. Wild, *New orientable sequences*, Lean with
standard axioms):

1. **Sliding windows and sequence reversal (`ℤ → α`)**:
   `seqWindow`, `reverseSeq`, periodicity transport, and window correspondence under reversal.
2. **Modular sequences (`ℤ → ZMod k`)**:
   `IsWindowSequence`, `IsDeBruijnSequence` (with finite-pigeonhole characterization
   `isDeBruijnSequence_iff_isWindowSequence`), and `IsOrientableSequence` ($\mathcal{OS}_k(n)$).
3. **Concrete non-vacuity and non-tautology witnesses over `ZMod 3`**:
   `ternaryModSeq`, `isOrientableSequence_ternaryModSeq`, and `not_isOrientableSequence_const_zero`.

## Main declarations

- `seqWindow`, `reverseSeq`, `exists_seqWindow_eq_iff_exists_lt_period`,
  `exists_seqWindow_reverseSeq_iff`
- `IsWindowSequence`, `IsDeBruijnSequence`, `isDeBruijnSequence_iff_isWindowSequence`,
  `IsOrientableSequence`
- `ternaryModSeq`, `isOrientableSequence_ternaryModSeq`, `not_isOrientableSequence_const_zero`

## Source correspondence

Formalizes Section 1.2 (`\label{section:Introduction}`, lines 110–132, 153–156) of
`arXiv:2507.02526` (`Orientable_tuple_construction_250703_w_bbl.tex`,
`arXiv:2507.02526v1`):
- Sliding windows `seqWindow` ($\mathbf{s}_n(i)$), reversed sequence `reverseSeq`, and
  `IsWindowSequence` (Definition 1.1).
- `IsDeBruijnSequence` and `isDeBruijnSequence_iff_isWindowSequence`.
- `IsOrientableSequence` (Definition 1.2, $\mathcal{OS}_k(n)$).

## Formalization notes

None.
-/

@[expose] public section

open Function

namespace Papers.arxiv_2507_02526

/-! ### 1. Sliding Windows and Reversed Sequences (`ℤ → α`) -/

section Sequences
variable {α : Type*}

/-- The length-`n` sliding window `s_n(i) = (S(i), S(i + 1), ..., S(i + n - 1))` of a bi-infinite
sequence `S : ℤ → α` at position `i : ℤ`. -/
def seqWindow (n : ℕ) (S : ℤ → α) (i : ℤ) : Fin n → α := fun j ↦ S (i + j.1)
lemma seqWindow_def (n : ℕ) (S : ℤ → α) (i : ℤ) : seqWindow n S i = fun j ↦ S (i + j.1) := rfl
@[simp, grind =] theorem seqWindow_apply (n : ℕ) (S : ℤ → α) (i : ℤ) (j : Fin n) :
    seqWindow n S i j = S (i + j.1) := rfl
@[simp, grind =] theorem wordPrefix_seqWindow (n : ℕ) (S : ℤ → α) (i : ℤ) :
    wordPrefix (seqWindow n S i) = seqWindow (n - 1) S i := rfl
@[simp, grind =] theorem wordSuffix_seqWindow (n : ℕ) (S : ℤ → α) (i : ℤ) :
    wordSuffix (seqWindow n S i) = seqWindow (n - 1) S (i + 1) := by
  ext j; simp only [wordSuffix_apply, seqWindow_apply]; congr 1; omega

/-- If `S : ℤ → α` is `m`-periodic, then `seqWindow n S` is also `m`-periodic. -/
theorem periodic_seqWindow {S : ℤ → α} {m : ℤ} (hS : Periodic S m) (n : ℕ) :
    Periodic (seqWindow n S) m := fun i ↦ by
  ext j; simp only [seqWindow_apply]; rw [show i + m + (j.1 : ℤ) = (i + j.1) + m by omega, hS]

/-- Congruent positions modulo the period `m` have identical length-`n` sliding windows. -/
theorem seqWindow_eq_of_modEq {S : ℤ → α} {m : ℤ} (hS : Periodic S m) (n : ℕ) {i j : ℤ}
    (hij : i ≡ j [ZMOD m]) : seqWindow n S i = seqWindow n S j := by
  obtain ⟨q, hq⟩ := hij.symm.dvd
  obtain rfl : i = j + m * q := by omega
  simpa [mul_comm] using (periodic_seqWindow hS n).int_mul q j

/-- For an `m`-periodic sequence (`1 ≤ m`), an `n`-tuple occurs at some integer index if and only
if it occurs at an index `0 ≤ i < m`. -/
theorem exists_seqWindow_eq_iff_exists_lt_period {n m : ℕ} {S : ℤ → α} (hm : 1 ≤ m)
    (hper : Periodic S (m : ℤ)) (u : Fin n → α) :
    (∃ i : ℤ, seqWindow n S i = u) ↔ ∃ i < m, seqWindow n S (i : ℤ) = u := by
  refine ⟨?_, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
  rintro ⟨i, rfl⟩
  have hnonneg : 0 ≤ i % (m : ℤ) := Int.emod_nonneg i (by omega)
  have hlt : i % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos i (by omega)
  let r : ℕ := (i % (m : ℤ)).natAbs
  have hr_cast : (r : ℤ) = i % (m : ℤ) := Int.natAbs_of_nonneg hnonneg
  refine ⟨r, by omega, seqWindow_eq_of_modEq hper n ?_⟩
  rw [hr_cast]; exact Int.mod_modEq i (m : ℤ)

/-- The reversed bi-infinite sequence `S^R(i) = S(-i)`. -/
def reverseSeq (S : ℤ → α) : ℤ → α := fun i ↦ S (-i)
lemma reverseSeq_def (S : ℤ → α) : reverseSeq S = fun i ↦ S (-i) := rfl
@[simp, grind =] theorem reverseSeq_apply (S : ℤ → α) (i : ℤ) : reverseSeq S i = S (-i) := rfl
@[simp, grind =] theorem reverseSeq_reverseSeq (S : ℤ → α) :
    reverseSeq (reverseSeq S) = S := by ext i; simp
/-- Sequence reversal is an involution on `ℤ → α`. -/
theorem reverseSeq_involutive : Involutive (reverseSeq (α := α)) := reverseSeq_reverseSeq
/-- Sequence reversal is injective on `ℤ → α`. -/
theorem reverseSeq_injective : Injective (reverseSeq (α := α)) := reverseSeq_involutive.injective
/-- Sequence reversal is bijective on `ℤ → α`. -/
theorem reverseSeq_bijective : Bijective (reverseSeq (α := α)) := reverseSeq_involutive.bijective

/-- Reversing a periodic sequence preserves its period. -/
theorem periodic_reverseSeq {S : ℤ → α} {m : ℤ} (hS : Periodic S m) :
    Periodic (reverseSeq S) m := fun i ↦ by
  simpa only [reverseSeq_apply, show -(i + m) + m = -i by omega] using (hS (-(i + m))).symm
theorem periodic_reverseSeq_iff {S : ℤ → α} {m : ℤ} :
    Periodic (reverseSeq S) m ↔ Periodic S m :=
  ⟨fun h ↦ reverseSeq_reverseSeq S ▸ periodic_reverseSeq h, periodic_reverseSeq⟩

/-- For `1 ≤ n`, the sliding window of `reverseSeq S` at `i` is the reversal of the sliding window
of `S` at `-(i + (n - 1))`. -/
theorem seqWindow_reverseSeq {n : ℕ} (hn : 1 ≤ n) (S : ℤ → α) (i : ℤ) :
    seqWindow n (reverseSeq S) i = reverseWord (seqWindow n S (-(i + (n - 1 : ℕ)))) := by
  ext ⟨j, hj⟩; rw [seqWindow_apply, reverseSeq_apply, reverseWord_apply_mk, seqWindow_apply]
  congr 1; dsimp; omega

/-- Dual form of `seqWindow_reverseSeq`: reversing `seqWindow n S i` yields a sliding window of
`reverseSeq S`. -/
theorem reverseWord_seqWindow {n : ℕ} (hn : 1 ≤ n) (S : ℤ → α) (i : ℤ) :
    reverseWord (seqWindow n S i) = seqWindow n (reverseSeq S) (-(i + (n - 1 : ℕ))) := by
  rw [seqWindow_reverseSeq hn, show -(-(i + (n - 1 : ℕ)) + (n - 1 : ℕ)) = i by omega]

/-- For `1 ≤ n`, a word `u` occurs as a length-`n` window of `reverseSeq S` if and only if
`reverseWord u` occurs as a length-`n` window of `S`. -/
theorem exists_seqWindow_reverseSeq_iff {n : ℕ} (hn : 1 ≤ n) (S : ℤ → α) (u : Fin n → α) :
    (∃ i : ℤ, seqWindow n (reverseSeq S) i = u) ↔ ∃ j : ℤ, seqWindow n S j = reverseWord u :=
  ⟨fun ⟨i, hi⟩ ↦
    ⟨-(i + (n - 1 : ℕ)), by rw [← hi, seqWindow_reverseSeq hn, reverseWord_reverseWord]⟩,
   fun ⟨j, hj⟩ ↦
    ⟨-(j + (n - 1 : ℕ)), by rw [← reverseWord_seqWindow hn, hj, reverseWord_reverseWord]⟩⟩

end Sequences

/-! ### 2. Window, De Bruijn, and Orientable Sequences (`ℤ → ZMod k`) -/

section ZModSequences

/-- A `k`-ary `n`-window sequence `S : ℤ → ZMod k` of period `m` (`2 ≤ k`, `2 ≤ n`, `1 ≤ m`):
`S` is `m`-periodic and any two positions with equal length-`n` windows are congruent modulo `m`. -/
def IsWindowSequence (k n m : ℕ) (S : ℤ → ZMod k) : Prop :=
  2 ≤ k ∧ 2 ≤ n ∧ 1 ≤ m ∧ Periodic S (m : ℤ) ∧
    ∀ i j : ℤ, seqWindow n S i = seqWindow n S j → i ≡ j [ZMOD (m : ℤ)]
lemma isWindowSequence_def (k n m : ℕ) (S : ℤ → ZMod k) :
    IsWindowSequence k n m S =
      (2 ≤ k ∧ 2 ≤ n ∧ 1 ≤ m ∧ Periodic S (m : ℤ) ∧
        ∀ i j : ℤ, seqWindow n S i = seqWindow n S j → i ≡ j [ZMOD (m : ℤ)]) := rfl
@[grind =] theorem isWindowSequence_iff {k n m : ℕ} {S : ℤ → ZMod k} :
    IsWindowSequence k n m S ↔
      2 ≤ k ∧ 2 ≤ n ∧ 1 ≤ m ∧ Periodic S (m : ℤ) ∧
        ∀ i j : ℤ, seqWindow n S i = seqWindow n S j → i ≡ j [ZMOD (m : ℤ)] := .rfl
/-- Alphabet bound `2 ≤ k` extracted from `IsWindowSequence k n m S`. -/
theorem IsWindowSequence.two_le_k {k n m : ℕ} {S : ℤ → ZMod k} (h : IsWindowSequence k n m S) :
    2 ≤ k := h.1
/-- Window order bound `2 ≤ n` extracted from `IsWindowSequence k n m S`. -/
theorem IsWindowSequence.two_le_n {k n m : ℕ} {S : ℤ → ZMod k} (h : IsWindowSequence k n m S) :
    2 ≤ n := h.2.1
/-- Period lower bound `1 ≤ m` extracted from `IsWindowSequence k n m S`. -/
theorem IsWindowSequence.one_le_m {k n m : ℕ} {S : ℤ → ZMod k} (h : IsWindowSequence k n m S) :
    1 ≤ m := h.2.2.1
/-- Nonzeroness of the alphabet modulus `k` extracted from `IsWindowSequence k n m S`. -/
theorem IsWindowSequence.neZero_k {k n m : ℕ} {S : ℤ → ZMod k} (h : IsWindowSequence k n m S) :
    NeZero k := ⟨by have := h.1; omega⟩
/-- Periodicity `Periodic S m` extracted from `IsWindowSequence k n m S`. -/
theorem IsWindowSequence.periodic {k n m : ℕ} {S : ℤ → ZMod k} (h : IsWindowSequence k n m S) :
    Periodic S (m : ℤ) := h.2.2.2.1
/-- Equal `n`-windows in an `n`-window sequence occur at indices congruent modulo `m`. -/
theorem IsWindowSequence.modEq_of_seqWindow_eq {k n m : ℕ} {S : ℤ → ZMod k}
    (h : IsWindowSequence k n m S) {i j : ℤ} (hij : seqWindow n S i = seqWindow n S j) :
    i ≡ j [ZMOD (m : ℤ)] := h.2.2.2.2 i j hij

/-- Two positions in an `n`-window sequence of period `m` have equal length-`n` windows if and only
if they are congruent modulo `m`. -/
theorem seqWindow_eq_iff_modEq {k n m : ℕ} {S : ℤ → ZMod k} (h : IsWindowSequence k n m S)
    {i j : ℤ} : seqWindow n S i = seqWindow n S j ↔ i ≡ j [ZMOD (m : ℤ)] :=
  ⟨h.modEq_of_seqWindow_eq, seqWindow_eq_of_modEq h.periodic n⟩
alias IsWindowSequence.seqWindow_eq_iff_modEq := seqWindow_eq_iff_modEq

/-- On `Fin m`, the sliding-window map `r ↦ seqWindow n S r` of an `n`-window sequence of period
`m` is injective. -/
theorem IsWindowSequence.injective_seqWindow_fin {k n m : ℕ} {S : ℤ → ZMod k}
    (h : IsWindowSequence k n m S) : Injective (fun r : Fin m ↦ seqWindow n S (r.1 : ℤ)) := by
  intro r₁ r₂ heq
  have hmod : (r₁.1 : ℤ) ≡ (r₂.1 : ℤ) [ZMOD (m : ℤ)] := h.modEq_of_seqWindow_eq heq
  rw [Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at hmod
  exact Fin.ext (Int.ofNat.inj hmod)

/-- The period `m` of an `n`-window sequence is uniquely determined by `S` and `n`. -/
theorem IsWindowSequence.period_unique {k n m₁ m₂ : ℕ} {S : ℤ → ZMod k}
    (h₁ : IsWindowSequence k n m₁ S) (h₂ : IsWindowSequence k n m₂ S) : m₁ = m₂ := by
  have hdvd₁₂ : m₁ ∣ m₂ := by
    have heq : seqWindow n S (m₂ : ℤ) = seqWindow n S 0 := by
      simpa using periodic_seqWindow h₂.periodic n 0
    exact Int.ofNat_dvd.mp ((Int.modEq_zero_iff_dvd).mp (h₁.modEq_of_seqWindow_eq heq))
  have hdvd₂₁ : m₂ ∣ m₁ := by
    have heq : seqWindow n S (m₁ : ℤ) = seqWindow n S 0 := by
      simpa using periodic_seqWindow h₁.periodic n 0
    exact Int.ofNat_dvd.mp ((Int.modEq_zero_iff_dvd).mp (h₂.modEq_of_seqWindow_eq heq))
  exact Nat.dvd_antisymm hdvd₁₂ hdvd₂₁

/-- The period `m` of any `k`-ary `n`-window sequence is at most `k ^ n`. -/
theorem IsWindowSequence.period_le_pow {k n m : ℕ} {S : ℤ → ZMod k}
    (h : IsWindowSequence k n m S) : m ≤ k ^ n := by
  have : NeZero k := h.neZero_k
  calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
    _ ≤ Fintype.card (Fin n → ZMod k) := Fintype.card_le_of_injective _ h.injective_seqWindow_fin
    _ = k ^ n := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Reversing an `n`-window sequence of period `m` yields an `n`-window sequence of period `m`. -/
theorem IsWindowSequence.reverseSeq {k n m : ℕ} {S : ℤ → ZMod k}
    (h : IsWindowSequence k n m S) : IsWindowSequence k n m (reverseSeq S) := by
  refine ⟨h.1, h.2.1, h.2.2.1, periodic_reverseSeq h.periodic, fun i j hij ↦ ?_⟩
  have hn1 : 1 ≤ n := by have := h.2.1; omega
  rw [seqWindow_reverseSeq hn1, seqWindow_reverseSeq hn1, reverseWord_inj] at hij
  have hneg := (h.modEq_of_seqWindow_eq hij).neg
  simp only [neg_neg] at hneg
  exact Int.ModEq.add_right_cancel' (n - 1 : ℕ) hneg
@[simp] theorem isWindowSequence_reverseSeq_iff {k n m : ℕ} {S : ℤ → ZMod k} :
    IsWindowSequence k n m (reverseSeq S) ↔ IsWindowSequence k n m S :=
  ⟨fun h ↦ reverseSeq_reverseSeq S ▸ h.reverseSeq, IsWindowSequence.reverseSeq⟩

/-- A `k`-ary de Bruijn sequence of order `n`: a `k`-ary `n`-window sequence of period `k ^ n` in
which every `k`-ary `n`-tuple appears as a length-`n` window. -/
def IsDeBruijnSequence (k n : ℕ) (S : ℤ → ZMod k) : Prop :=
  IsWindowSequence k n (k ^ n) S ∧ ∀ u : Fin n → ZMod k, ∃ i : ℤ, seqWindow n S i = u
lemma isDeBruijnSequence_def (k n : ℕ) (S : ℤ → ZMod k) :
    IsDeBruijnSequence k n S =
      (IsWindowSequence k n (k ^ n) S ∧ ∀ u : Fin n → ZMod k, ∃ i : ℤ, seqWindow n S i = u) := rfl
@[grind =] theorem isDeBruijnSequence_iff {k n : ℕ} {S : ℤ → ZMod k} :
    IsDeBruijnSequence k n S ↔
      IsWindowSequence k n (k ^ n) S ∧ ∀ u : Fin n → ZMod k, ∃ i : ℤ, seqWindow n S i = u := .rfl

/-- By finite pigeonhole, a `k`-ary sequence is a de Bruijn sequence of order `n` if and only if it
is an `n`-window sequence of period `k ^ n`. -/
theorem isDeBruijnSequence_iff_isWindowSequence {k n : ℕ} {S : ℤ → ZMod k} :
    IsDeBruijnSequence k n S ↔ IsWindowSequence k n (k ^ n) S := by
  refine ⟨And.left, fun h ↦ ⟨h, fun u ↦ ?_⟩⟩
  have : NeZero k := h.neZero_k
  have hcard : Fintype.card (Fin (k ^ n)) = Fintype.card (Fin n → ZMod k) := by
    rw [Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  obtain ⟨r, hr⟩ :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h.injective_seqWindow_fin, hcard⟩).2 u
  exact ⟨r.1, hr⟩

/-- A `k`-ary orientable sequence of order `n` and period `m`: a `k`-ary `n`-window sequence of
period `m` such that no reversed length-`n` window occurs anywhere in `S`. -/
def IsOrientableSequence (k n m : ℕ) (S : ℤ → ZMod k) : Prop :=
  IsWindowSequence k n m S ∧ ∀ i j : ℤ, seqWindow n S i ≠ reverseWord (seqWindow n S j)
lemma isOrientableSequence_def (k n m : ℕ) (S : ℤ → ZMod k) :
    IsOrientableSequence k n m S =
      (IsWindowSequence k n m S ∧ ∀ i j : ℤ, seqWindow n S i ≠ reverseWord (seqWindow n S j)) :=
  rfl
@[grind =] theorem isOrientableSequence_iff {k n m : ℕ} {S : ℤ → ZMod k} :
    IsOrientableSequence k n m S ↔
      IsWindowSequence k n m S ∧ ∀ i j : ℤ, seqWindow n S i ≠ reverseWord (seqWindow n S j) :=
  .rfl
/-- Underlying `IsWindowSequence` witness extracted from `IsOrientableSequence k n m S`. -/
theorem IsOrientableSequence.isWindowSequence {k n m : ℕ} {S : ℤ → ZMod k}
    (h : IsOrientableSequence k n m S) : IsWindowSequence k n m S := h.1
/-- No length-`n` window of an orientable sequence equals the reversal of any length-`n` window. -/
theorem IsOrientableSequence.seqWindow_ne_reverseWord {k n m : ℕ} {S : ℤ → ZMod k}
    (h : IsOrientableSequence k n m S) (i j : ℤ) :
    seqWindow n S i ≠ reverseWord (seqWindow n S j) := h.2 i j

/-- Reversing an orientable sequence of order `n` and period `m` yields an orientable sequence of
order `n` and period `m`. -/
theorem IsOrientableSequence.reverseSeq {k n m : ℕ} {S : ℤ → ZMod k}
    (h : IsOrientableSequence k n m S) :
    IsOrientableSequence k n m (reverseSeq S) := by
  refine ⟨h.1.reverseSeq, fun i j hij ↦ ?_⟩
  have hn1 : 1 ≤ n := by have := h.1.two_le_n; omega
  rw [seqWindow_reverseSeq hn1, seqWindow_reverseSeq hn1, reverseWord_reverseWord] at hij
  exact h.2 _ _ hij.symm
@[simp] theorem isOrientableSequence_reverseSeq_iff {k n m : ℕ} {S : ℤ → ZMod k} :
    IsOrientableSequence k n m (reverseSeq S) ↔ IsOrientableSequence k n m S :=
  ⟨fun h ↦ reverseSeq_reverseSeq S ▸ h.reverseSeq, IsOrientableSequence.reverseSeq⟩

/-- Every length-`n` window occurring in an orientable sequence of order `n` is asymmetric. -/
theorem IsOrientableSequence.isAsymmetricWord_seqWindow {k n m : ℕ} {S : ℤ → ZMod k}
    (h : IsOrientableSequence k n m S) (i : ℤ) : IsAsymmetricWord (seqWindow n S i) :=
  isAsymmetricWord_iff_reverseWord_ne.mpr (h.2 i i).symm

/-- In an orientable sequence `S`, no length-`n` window of `S` occurs as a length-`n` window of
`reverseSeq S`. -/
theorem IsOrientableSequence.seqWindow_ne_seqWindow_reverseSeq {k n m : ℕ} {S : ℤ → ZMod k}
    (h : IsOrientableSequence k n m S) (i j : ℤ) :
    seqWindow n S i ≠ seqWindow n (Papers.arxiv_2507_02526.reverseSeq S) j := by
  have hn1 : 1 ≤ n := by have := h.1.two_le_n; omega
  rw [seqWindow_reverseSeq hn1]; exact h.2 i _

end ZModSequences

/-! ### 3. Concrete Non-Vacuity and Non-Tautology Sequence Witnesses over `ZMod 3` -/

section SequenceWitnesses

/-- The canonical ternary sequence `S(i) = (i : ZMod 3)` of period `3`. -/
def ternaryModSeq (i : ℤ) : ZMod 3 := (i : ZMod 3)
lemma ternaryModSeq_def (i : ℤ) : ternaryModSeq i = (i : ZMod 3) := rfl
@[simp] theorem ternaryModSeq_apply (i : ℤ) : ternaryModSeq i = (i : ZMod 3) := rfl

/-- Positive witness: `S(i) = (i : ZMod 3)` is a `3`-ary orientable sequence of order `2` and
optimal period `3`. -/
theorem isOrientableSequence_ternaryModSeq :
    IsOrientableSequence 3 2 3 ternaryModSeq := by
  refine ⟨⟨by decide, by decide, by decide, ?_, ?_⟩, ?_⟩
  · intro i
    rw [ternaryModSeq_apply, ternaryModSeq_apply]
    exact (ZMod.intCast_eq_intCast_iff (i + 3) i 3).mpr (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)
  · intro i j hij
    have h0 : (i : ZMod 3) = (j : ZMod 3) := by
      simpa [ternaryModSeq_apply] using congrFun hij 0
    exact (ZMod.intCast_eq_intCast_iff i j 3).mp h0
  · intro i j hij
    have h0 : (i : ZMod 3) = (j : ZMod 3) + 1 := by
      simpa [ternaryModSeq_apply, reverseWord_apply] using congrFun hij 0
    have h1 : (i : ZMod 3) + 1 = (j : ZMod 3) := by
      simpa [ternaryModSeq_apply, reverseWord_apply] using congrFun hij 1
    have h2 : (2 : ZMod 3) = 0 := by
      calc (2 : ZMod 3) = ((j : ZMod 3) + 1 + 1) - (j : ZMod 3) := by ring
        _ = (j : ZMod 3) - (j : ZMod 3) := by rw [← h0, h1]
        _ = 0 := sub_self _
    exact absurd h2 (by decide)

/-- Non-tautology witness: the constant zero sequence on `ZMod 3` is not orientable of order `2`
for any period `m`. -/
theorem not_isOrientableSequence_const_zero (m : ℕ) :
    ¬ IsOrientableSequence 3 2 m (fun _ : ℤ ↦ (0 : ZMod 3)) :=
  fun h ↦ h.2 0 0 rfl

end SequenceWitnesses

end Papers.arxiv_2507_02526
