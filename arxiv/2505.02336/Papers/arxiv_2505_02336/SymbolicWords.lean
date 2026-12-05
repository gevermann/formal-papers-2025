module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derong Kong, Beibei Sun, Zhiqiang Wang,
   "Open dynamical systems with a moving hole", arXiv:2505.02336,
   https://arxiv.org/abs/2505.02336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Countable
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symbolic Words, Counting Estimates, and De Bruijn Transition Matrices

Symbolic dynamics, finite-word counting inequalities, quasi-multiplicative extension estimates,
De Bruijn transition matrices, and progressively overlapping / totally distinct sequence theory
for open dynamical systems with a moving hole (`arXiv:2505.02336`).

## Main declarations

- `MovingHole.shift`, `MovingHole.prefixWord`, `MovingHole.subword`, `MovingHole.wordSubword`,
  `MovingHole.wordAppend`: shift and finite-word operations.
- `MovingHole.symbolicSurvivor`, `MovingHole.survivorWords`, `MovingHole.survivorWordsExt`,
  `MovingHole.card_survivorWords_add_eq_sum_ext`: symbolic survivor words and extensions.
- `MovingHole.card_survivorWordsExt_one_le`, `MovingHole.le_card_survivorWordsExt_one`,
  `MovingHole.card_survivorWords_succ_bounds`, `MovingHole.card_survivorWords_bounds`,
  `MovingHole.exists_mem_symbolicSurvivor_prefixWord`,
  `MovingHole.image_prefixWord_symbolicSurvivor`, `MovingHole.card_survivorWords_of_m_eq_one`:
  one-step growth bounds, prefix projection, and the $m = 1$ count.
- `MovingHole.card_survivorWordsExt_bounds`, `MovingHole.card_survivorWordsExt_key_estimate`,
  `MovingHole.card_survivorWords_add_bounds_shifted`, `MovingHole.transitionMatrix`,
  `MovingHole.card_survivorWords_eq_sum_prod`: quasi-multiplicative bounds and matrix counting.
- `MovingHole.IsProgressivelyOverlappingAt`, `MovingHole.IsProgressivelyOverlapping`,
  `MovingHole.IsTotallyDistinctAt`, `MovingHole.IsTotallyDistinct`,
  `MovingHole.uncountable_isProgressivelyOverlapping`, `MovingHole.uncountable_isTotallyDistinct`,
  `MovingHole.card_survivorWords_add_eq_of_isProgressivelyOverlappingAt`,
  `MovingHole.card_survivorWords_add_eq_of_isTotallyDistinctAt`: PO/TD families and recurrences.

## Source correspondence

- `Revision-Kong-Sun-Wang-2025.tex`:
  Section 1.1, Section 2, and Section 3.

## Formalization Notes

None.
-/

@[expose] public section
open Function Set

namespace MovingHole

/-! ### Symbolic shift, finite words, and survivor prefixes -/

section Words
variable {α : Type*}

/-- The left shift map on infinite sequences `ℕ → α`. -/
def shift (x : ℕ → α) : ℕ → α := fun n ↦ x (n + 1)

theorem shift_def (x : ℕ → α) : shift x = fun n ↦ x (n + 1) := rfl

@[simp, grind =] theorem shift_apply (x : ℕ → α) (n : ℕ) : shift x n = x (n + 1) := rfl

@[simp, grind =]
theorem shift_iterate_apply (n k : ℕ) (x : ℕ → α) : shift^[n] x k = x (n + k) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', shift_apply, ih]; ring_nf

/-- The length-`k` prefix word of an infinite sequence `x : ℕ → α`. -/
def prefixWord (k : ℕ) (x : ℕ → α) : Fin k → α := fun i ↦ x i.1

theorem prefixWord_def (k : ℕ) (x : ℕ → α) : prefixWord k x = fun i ↦ x i.1 := rfl

@[simp, grind =]
theorem prefixWord_apply (k : ℕ) (x : ℕ → α) (i : Fin k) : prefixWord k x i = x i.1 := rfl

/-- The contiguous subword of length `m` starting at index `n` in an infinite sequence. -/
def subword (x : ℕ → α) (n m : ℕ) : Fin m → α := fun j ↦ x (n + j.1)

theorem subword_def (x : ℕ → α) (n m : ℕ) : subword x n m = fun j ↦ x (n + j.1) := rfl

@[simp, grind =]
theorem subword_apply (x : ℕ → α) (n m : ℕ) (j : Fin m) : subword x n m j = x (n + j.1) := rfl

@[simp] theorem subword_zero (x : ℕ → α) (m : ℕ) : subword x 0 m = prefixWord m x := by ext; simp

@[simp] theorem subword_shift_iterate (x : ℕ → α) (k n m : ℕ) :
    subword (shift^[k] x) n m = subword x (k + n) m := by ext; simp [Nat.add_assoc]

/-- The contiguous subword of length `m` starting at index `n` in a finite word of length `k`. -/
def wordSubword {k : ℕ} (c : Fin k → α) (n m : ℕ) (h : n + m ≤ k) : Fin m → α :=
  fun j ↦ c ⟨n + j.1, by omega⟩

theorem wordSubword_def {k : ℕ} (c : Fin k → α) (n m : ℕ) (h : n + m ≤ k) :
    wordSubword c n m h = fun j ↦ c ⟨n + j.1, by omega⟩ := rfl

@[simp, grind =]
theorem wordSubword_apply {k : ℕ} (c : Fin k → α) (n m : ℕ) (h : n + m ≤ k) (j : Fin m) :
    wordSubword c n m h j = c ⟨n + j.1, by omega⟩ := rfl

@[simp] theorem wordSubword_prefixWord (x : ℕ → α) {k : ℕ} (n m : ℕ) (h : n + m ≤ k) :
    wordSubword (prefixWord k x) n m h = subword x n m := by ext; simp

/-- Extracting the full length-`k` subword starting at index `0` recovers `c`. -/
theorem wordSubword_zero_self {k : ℕ} (c : Fin k → α) : wordSubword c 0 k (by omega) = c := by
  ext; simp

/-- A subword of a prefix subword equals the corresponding subword of the ambient word. -/
theorem wordSubword_wordSubword {k : ℕ} (c : Fin k → α) {r n m : ℕ}
    (hr : 0 + r ≤ k) (hn : n + m ≤ r) :
    wordSubword (wordSubword c 0 r hr) n m hn = wordSubword c n m (by omega) := by ext; simp

/-- Concatenation of two finite words `c : Fin k → α` and `d : Fin n → α`. -/
def wordAppend {k n : ℕ} (c : Fin k → α) (d : Fin n → α) : Fin (k + n) → α := Fin.append c d

theorem wordAppend_def {k n : ℕ} (c : Fin k → α) (d : Fin n → α) :
    wordAppend c d = Fin.append c d := rfl

@[simp, grind =]
theorem wordAppend_apply_castAdd {k n : ℕ} (c : Fin k → α) (d : Fin n → α) (i : Fin k) :
    wordAppend c d (Fin.castAdd n i) = c i := Fin.append_left c d i

@[simp, grind =]
theorem wordAppend_apply_natAdd {k n : ℕ} (c : Fin k → α) (d : Fin n → α) (j : Fin n) :
    wordAppend c d (Fin.natAdd k j) = d j := Fin.append_right c d j

/-- Indexing `wordAppend c d` below `k` reads from the prefix `c`. -/
theorem wordAppend_apply_lt {k n : ℕ} (c : Fin k → α) (d : Fin n → α) {i : ℕ} (hi : i < k) :
    wordAppend c d ⟨i, by omega⟩ = c ⟨i, hi⟩ := Fin.append_left c d ⟨i, hi⟩

/-- Indexing `wordAppend c d` at `k ≤ i` reads from the suffix `d` at `i - k`. -/
theorem wordAppend_apply_ge {k n : ℕ} (c : Fin k → α) (d : Fin n → α) {i : ℕ}
    (hk : k ≤ i) (hi : i < k + n) : wordAppend c d ⟨i, hi⟩ = d ⟨i - k, by omega⟩ := by
  have h : (⟨i, hi⟩ : Fin (k + n)) = Fin.natAdd k ⟨i - k, by omega⟩ := Fin.ext (by simp; omega)
  rw [h, wordAppend_apply_natAdd]

@[simp] theorem wordAppend_eq_iff {k n : ℕ} {c₁ c₂ : Fin k → α} {d₁ d₂ : Fin n → α} :
    wordAppend c₁ d₁ = wordAppend c₂ d₂ ↔ c₁ = c₂ ∧ d₁ = d₂ :=
  ⟨fun h ↦ ⟨funext fun i ↦ by simpa using congr_fun h (Fin.castAdd n i),
    funext fun j ↦ by simpa using congr_fun h (Fin.natAdd k j)⟩, by rintro ⟨rfl, rfl⟩; rfl⟩

/-- A subword of `wordAppend c d` lying entirely in the prefix equals the subword of `c`. -/
theorem wordSubword_wordAppend_left {k n : ℕ} (c : Fin k → α) (d : Fin n → α)
    {r s : ℕ} (h : r + s ≤ k) :
    wordSubword (wordAppend c d) r s (by omega) = wordSubword c r s h :=
  funext fun j ↦ by simp only [wordSubword_apply]; exact wordAppend_apply_lt c d (by omega)

/-- A subword of `wordAppend c d` starting at or past `k` equals the shifted subword of `d`. -/
theorem wordSubword_wordAppend_right {k n : ℕ} (c : Fin k → α) (d : Fin n → α)
    {r s : ℕ} (hr : k ≤ r) (h : r + s ≤ k + n) :
    wordSubword (wordAppend c d) r s h = wordSubword d (r - k) s (by omega) := funext fun j ↦ by
  simp only [wordSubword_apply]; rw [wordAppend_apply_ge c d (by omega)]
  exact congrArg d (Fin.ext (by simp; omega))

end Words

section SurvivorWords
variable {b m : ℕ}

/-- The symbolic survivor set `Σ^ω` of sequences avoiding `ω n` at every shift `n`. -/
def symbolicSurvivor (ω : ℕ → Fin m → Fin b) : Set (ℕ → Fin b) :=
  {x | ∀ n : ℕ, subword x n m ≠ ω n}

theorem symbolicSurvivor_def (ω : ℕ → Fin m → Fin b) :
    symbolicSurvivor ω = {x | ∀ n : ℕ, subword x n m ≠ ω n} := rfl

@[simp, grind =]
theorem mem_symbolicSurvivor_iff (ω : ℕ → Fin m → Fin b) (x : ℕ → Fin b) :
    x ∈ symbolicSurvivor ω ↔ ∀ n : ℕ, subword x n m ≠ ω n := Iff.rfl

/-- Shifting an element of `symbolicSurvivor ω` by `k` lands in the `k`-shifted survivor set. -/
theorem shift_iterate_mem_symbolicSurvivor {ω : ℕ → Fin m → Fin b} {x : ℕ → Fin b}
    (hx : x ∈ symbolicSurvivor ω) (k : ℕ) :
    shift^[k] x ∈ symbolicSurvivor (fun j ↦ ω (k + j)) := fun j ↦ by
  rw [subword_shift_iterate]; exact hx (k + j)

/-- The finite set of admissible length-`k` words avoiding `ω n` at every valid index `n`. -/
def survivorWords (ω : ℕ → Fin m → Fin b) (k : ℕ) : Finset (Fin k → Fin b) :=
  Finset.univ.filter fun c ↦ ∀ (n : Fin (k + 1)) (h : n.1 + m ≤ k), wordSubword c n.1 m h ≠ ω n.1

theorem survivorWords_def (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    survivorWords ω k = Finset.univ.filter fun c ↦
      ∀ (n : Fin (k + 1)) (h : n.1 + m ≤ k), wordSubword c n.1 m h ≠ ω n.1 := rfl

@[simp, grind =]
theorem mem_survivorWords_iff (ω : ℕ → Fin m → Fin b) {k : ℕ} (c : Fin k → Fin b) :
    c ∈ survivorWords ω k ↔ ∀ (n : ℕ) (h : n + m ≤ k), wordSubword c n m h ≠ ω n := by
  rw [survivorWords_def, Finset.mem_filter]
  exact ⟨fun h n hn ↦ h.2 ⟨n, by omega⟩ hn, fun h ↦ ⟨Finset.mem_univ c, fun n hn ↦ h n.1 hn⟩⟩

/-- For `k < m`, every length-`k` word is admissible. -/
theorem survivorWords_eq_univ_of_lt (ω : ℕ → Fin m → Fin b) {k : ℕ} (hk : k < m) :
    survivorWords ω k = Finset.univ := by
  ext c; simp only [mem_survivorWords_iff, Finset.mem_univ, iff_true]; intro n h; omega

/-- For `k < m`, `(survivorWords ω k).card = b ^ k`. -/
theorem card_survivorWords_of_lt (ω : ℕ → Fin m → Fin b) {k : ℕ} (hk : k < m) :
    (survivorWords ω k).card = b ^ k := by
  rw [survivorWords_eq_univ_of_lt ω hk, Finset.card_univ]; simp

/-- For `1 ≤ m`, there is a unique length-`0` admissible word. -/
theorem card_survivorWords_zero (ω : ℕ → Fin m → Fin b) (hm : 1 ≤ m) :
    (survivorWords ω 0).card = 1 := by simpa using card_survivorWords_of_lt ω hm

/-- At length `m`, exactly one word (`ω 0`) is forbidden: `(survivorWords ω m).card = b ^ m - 1`. -/
theorem card_survivorWords_of_eq (ω : ℕ → Fin m → Fin b) :
    (survivorWords ω m).card = b ^ m - 1 := by
  have hsub : survivorWords ω m = Finset.univ.erase (ω 0) := by
    ext c; simp only [mem_survivorWords_iff, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    exact ⟨fun h ↦ by simpa [wordSubword_zero_self] using h 0 (by omega),
      fun h n hn ↦ by obtain rfl : n = 0 := (by omega); rwa [wordSubword_zero_self]⟩
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; simp

/-- Every prefix of an admissible word in `survivorWords ω k` is admissible. -/
theorem wordSubword_mem_survivorWords {ω : ℕ → Fin m → Fin b} {k r : ℕ} {c : Fin k → Fin b}
    (hc : c ∈ survivorWords ω k) (hr : r ≤ k) :
    wordSubword c 0 r (by omega) ∈ survivorWords ω r := by
  rw [mem_survivorWords_iff] at hc ⊢
  intro n hn; rw [wordSubword_wordSubword c (by omega) hn]; exact hc n (by omega)

/-- If `wordAppend c d` is admissible, then its prefix `c` is admissible. -/
theorem mem_survivorWords_of_wordAppend {ω : ℕ → Fin m → Fin b} {k n : ℕ}
    {c : Fin k → Fin b} {d : Fin n → Fin b}
    (h : wordAppend c d ∈ survivorWords ω (k + n)) : c ∈ survivorWords ω k := by
  rw [mem_survivorWords_iff] at h ⊢
  intro r hr; rw [← wordSubword_wordAppend_left c d hr]; exact h r (by omega)

/-- Every finite prefix of a sequence in `symbolicSurvivor ω` lies in `survivorWords ω k`. -/
theorem prefixWord_mem_survivorWords {ω : ℕ → Fin m → Fin b} {x : ℕ → Fin b}
    (hx : x ∈ symbolicSurvivor ω) (k : ℕ) : prefixWord k x ∈ survivorWords ω k := by
  rw [mem_survivorWords_iff]; intro n h; rw [wordSubword_prefixWord]; exact hx n

/-- The finite set of length-`n` suffixes extending `c` inside `survivorWords ω (k + n)`. -/
def survivorWordsExt (ω : ℕ → Fin m → Fin b) {k : ℕ} (c : Fin k → Fin b) (n : ℕ) :
    Finset (Fin n → Fin b) :=
  Finset.univ.filter fun d ↦ wordAppend c d ∈ survivorWords ω (k + n)

theorem survivorWordsExt_def (ω : ℕ → Fin m → Fin b) {k : ℕ} (c : Fin k → Fin b) (n : ℕ) :
    survivorWordsExt ω c n =
      Finset.univ.filter fun d ↦ wordAppend c d ∈ survivorWords ω (k + n) := rfl

@[simp, grind =]
theorem mem_survivorWordsExt_iff (ω : ℕ → Fin m → Fin b) {k : ℕ} (c : Fin k → Fin b)
    {n : ℕ} (d : Fin n → Fin b) :
    d ∈ survivorWordsExt ω c n ↔ wordAppend c d ∈ survivorWords ω (k + n) := by
  simp [survivorWordsExt_def]

/-- Inadmissible prefixes admit no admissible extensions. -/
theorem survivorWordsExt_eq_empty_of_notMem {ω : ℕ → Fin m → Fin b} {k : ℕ}
    {c : Fin k → Fin b} (hc : c ∉ survivorWords ω k) (n : ℕ) :
    survivorWordsExt ω c n = ∅ := by
  ext d; simp only [mem_survivorWordsExt_iff, Finset.notMem_empty, iff_false]
  exact fun h ↦ hc (mem_survivorWords_of_wordAppend h)

/-- Exact partition decomposing `(survivorWords ω (k + n)).card` over length-`k` prefixes. -/
theorem card_survivorWords_add_eq_sum_ext (ω : ℕ → Fin m → Fin b) (k n : ℕ) :
    (survivorWords ω (k + n)).card = ∑ c ∈ survivorWords ω k, (survivorWordsExt ω c n).card := by
  classical
  rw [← Finset.card_sigma]; symm
  refine Finset.card_bij (fun p _ ↦ wordAppend p.1 p.2) ?_ ?_ ?_
  · rintro ⟨c, d⟩ hp
    exact (mem_survivorWordsExt_iff ω c d).mp (Finset.mem_sigma.mp hp).2
  · rintro ⟨c₁, d₁⟩ _ ⟨c₂, d₂⟩ _ h
    simp only [wordAppend_eq_iff] at h; rw [h.1, h.2]
  · intro w hw
    have happ : wordAppend (wordSubword w 0 k (by omega)) (wordSubword w k n (by omega)) = w := by
      funext i; by_cases hi : i.1 < k
      · simpa using wordAppend_apply_lt (wordSubword w 0 k _) (wordSubword w k n _) hi
      · rw [wordAppend_apply_ge _ _ (by omega) i.2, wordSubword_apply]
        exact congrArg w (Fin.ext (by simp; omega))
    exact ⟨⟨wordSubword w 0 k (by omega), wordSubword w k n (by omega)⟩,
      Finset.mem_sigma.mpr ⟨wordSubword_mem_survivorWords hw (Nat.le_add_right k n),
        (mem_survivorWordsExt_iff ω _ _).mpr (happ ▸ hw)⟩, happ⟩

end SurvivorWords

/-! ### One-step bounds, finite-prefix projection, and `m = 1` exact count -/
section OneStep
variable {b m : ℕ}

/-- Any prefix admits at most `b` one-step extensions. -/
theorem card_survivorWordsExt_one_le (ω : ℕ → Fin m → Fin b) {k : ℕ} (c : Fin k → Fin b) :
    (survivorWordsExt ω c 1).card ≤ b := (Finset.card_le_univ _).trans_eq (by simp)

/-- Every admissible prefix `c ∈ survivorWords ω k` has at least `b - 1` one-step extensions. -/
theorem le_card_survivorWordsExt_one {ω : ℕ → Fin m → Fin b} (hm : 1 ≤ m) {k : ℕ}
    {c : Fin k → Fin b} (hc : c ∈ survivorWords ω k) :
    b - 1 ≤ (survivorWordsExt ω c 1).card := by
  by_cases hkm : k + 1 < m
  · have huniv : survivorWordsExt ω c 1 = Finset.univ := by
      ext d; simp [survivorWords_eq_univ_of_lt ω hkm]
    rw [huniv, Finset.card_univ]; simp only [Fintype.card_fun, Fintype.card_fin, pow_one]; omega
  · let forb : Fin 1 → Fin b := fun _ ↦ ω (k + 1 - m) ⟨m - 1, by omega⟩
    have hsub : Finset.univ.erase forb ⊆ survivorWordsExt ω c 1 := by
      intro d hd; rw [Finset.mem_erase] at hd; rw [mem_survivorWordsExt_iff, mem_survivorWords_iff]
      intro n hn; by_cases hnk : n + m ≤ k
      · rw [wordSubword_wordAppend_left c d hnk]; exact (mem_survivorWords_iff ω c).mp hc n hnk
      · obtain rfl : n = k + 1 - m := by omega
        intro heq; apply hd.1; funext j; obtain rfl : j = 0 := Subsingleton.elim j 0
        have hval := congr_fun heq ⟨m - 1, by omega⟩; simp only [wordSubword_apply] at hval
        exact (congrArg d (Subsingleton.elim _ 0)).symm.trans ((wordAppend_apply_ge c d
          (by omega : k ≤ k + 1 - m + (m - 1)) (by omega)).symm.trans hval)
    calc b - 1 = (Finset.univ : Finset (Fin 1 → Fin b)).card - 1 := by simp
      _ = (Finset.univ.erase forb).card := (Finset.card_erase_of_mem (Finset.mem_univ forb)).symm
      _ ≤ (survivorWordsExt ω c 1).card := Finset.card_le_card hsub

/-- One-step cardinality bounds: `(b - 1) |Σ_k| ≤ |Σ_{k+1}| ≤ b |Σ_k|`. -/
theorem card_survivorWords_succ_bounds (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    (b - 1) * (survivorWords ω k).card ≤ (survivorWords ω (k + 1)).card ∧
      (survivorWords ω (k + 1)).card ≤ b * (survivorWords ω k).card := by
  rw [card_survivorWords_add_eq_sum_ext ω k 1]
  exact ⟨by simpa [Finset.sum_const, smul_eq_mul, mul_comm] using
      Finset.sum_le_sum (s := survivorWords ω k) fun c hc ↦ le_card_survivorWordsExt_one hm hc,
    by simpa [Finset.sum_const, smul_eq_mul, mul_comm] using
      Finset.sum_le_sum (s := survivorWords ω k) fun c _ ↦ card_survivorWordsExt_one_le ω c⟩

/-- Multi-step cardinality bounds: `(b - 1)^n |Σ_k| ≤ |Σ_{k+n}| ≤ b^n |Σ_k|`. -/
theorem card_survivorWords_add_bounds (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) (k n : ℕ) :
    (b - 1) ^ n * (survivorWords ω k).card ≤ (survivorWords ω (k + n)).card ∧
      (survivorWords ω (k + n)).card ≤ b ^ n * (survivorWords ω k).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := card_survivorWords_succ_bounds hm ω (k + n); rw [← Nat.add_assoc]
    exact ⟨by nlinarith [hstep.1, ih.1, show (b - 1) ^ (n + 1) = (b - 1) * (b - 1) ^ n by ring],
      by nlinarith [hstep.2, ih.2, show b ^ (n + 1) = b * b ^ n by ring]⟩

/-- Global cardinality bounds: `(b - 1)^k ≤ |Σ_k| ≤ b^k`. -/
theorem card_survivorWords_bounds (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    (b - 1) ^ k ≤ (survivorWords ω k).card ∧ (survivorWords ω k).card ≤ b ^ k := by
  have h := card_survivorWords_add_bounds hm ω 0 k
  rwa [card_survivorWords_zero ω hm, mul_one, mul_one, Nat.zero_add] at h

/-- For `2 ≤ b` and `1 ≤ m`, `survivorWords ω k` is nonempty for every length `k`. -/
theorem card_survivorWords_pos (hb : 2 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    0 < (survivorWords ω k).card :=
  lt_of_lt_of_le (pow_pos (by omega) k) (card_survivorWords_bounds hm ω k).1

/-- Every admissible prefix `c ∈ survivorWords ω k` extends to `x ∈ symbolicSurvivor ω`. -/
theorem exists_mem_symbolicSurvivor_prefixWord (hb : 2 ≤ b) (hm : 1 ≤ m)
    {ω : ℕ → Fin m → Fin b} {k : ℕ} {c : Fin k → Fin b} (hc : c ∈ survivorWords ω k) :
    ∃ x ∈ symbolicSurvivor ω, prefixWord k x = c := by
  let avoid (a : Fin b) : Fin b := if a.1 = 0 then ⟨1, hb⟩ else ⟨0, by omega⟩
  have havoid : ∀ a : Fin b, avoid a ≠ a := fun a h ↦ by
    have hv := congrArg Fin.val h
    by_cases ha : a.1 = 0 <;> simp [avoid, ha] at hv; exact ha hv.symm
  let x : ℕ → Fin b := fun i ↦ if hi : i < k then c ⟨i, hi⟩
    else if hm' : m ≤ i + 1 then avoid (ω (i + 1 - m) ⟨m - 1, by omega⟩) else ⟨0, by omega⟩
  refine ⟨x, fun n ↦ ?_, funext fun i ↦ by simp [x, i.2]⟩
  by_cases hnk : n + m ≤ k
  · have hsub : subword x n m = wordSubword c n m hnk :=
      funext fun j ↦ by simp [x, show n + j.1 < k by omega]
    rw [hsub]; exact (mem_survivorWords_iff ω c).mp hc n hnk
  · intro heq; have hv := congr_fun heq ⟨m - 1, by omega⟩
    simp only [subword_apply, x, show ¬ (n + (m - 1) < k) by omega,
      show m ≤ n + (m - 1) + 1 by omega, ↓reduceDIte] at hv
    rw [show n + (m - 1) + 1 - m = n by omega] at hv; exact havoid _ hv

/-- Exact finite-prefix projection: `survivorWords ω k` is `prefixWord k '' symbolicSurvivor ω`. -/
theorem image_prefixWord_symbolicSurvivor (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    (survivorWords ω k : Set (Fin k → Fin b)) = prefixWord k '' symbolicSurvivor ω := by
  ext c; simp only [Finset.mem_coe, Set.mem_image]
  exact ⟨fun hc ↦ exists_mem_symbolicSurvivor_prefixWord hb hm hc,
    by rintro ⟨x, hx, rfl⟩; exact prefixWord_mem_survivorWords hx k⟩

/-- For `2 ≤ b` and `1 ≤ m`, `symbolicSurvivor ω` is nonempty. -/
theorem symbolicSurvivor_nonempty (hb : 2 ≤ b) (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) :
    (symbolicSurvivor ω).Nonempty := by
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (card_survivorWords_pos hb hm ω 0)
  obtain ⟨x, hx, _⟩ := exists_mem_symbolicSurvivor_prefixWord hb hm hc; exact ⟨x, hx⟩

/-- When `m = 1`, `survivorWords ω k` has exact cardinality `(b - 1) ^ k`. -/
theorem card_survivorWords_of_m_eq_one (ω : ℕ → Fin 1 → Fin b) (k : ℕ) :
    (survivorWords ω k).card = (b - 1) ^ k := by
  classical
  have hmem : ∀ c : Fin k → Fin b, c ∈ survivorWords ω k ↔ ∀ i : Fin k, c i ≠ ω i.1 0 := fun c ↦
    (mem_survivorWords_iff ω c).trans ⟨fun h i heq ↦ h i.1 (by omega)
      (funext fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; simpa using heq),
      fun h n hn heq ↦ h ⟨n, by omega⟩ (by simpa using congr_fun heq 0)⟩
  let e : {c : Fin k → Fin b // c ∈ survivorWords ω k} ≃
      ∀ i : Fin k, {a : Fin b // a ≠ ω i.1 0} :=
    { toFun := fun ⟨c, hc⟩ i ↦ ⟨c i, (hmem c).mp hc i⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, (hmem _).mpr fun i ↦ (f i).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe (survivorWords ω k), Fintype.card_congr e, Fintype.card_pi]
  simp [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]

end OneStep

/-! ### Quasi-multiplicative counting estimates -/

section QuasiMultiplicative
variable {b m : ℕ}

/-- Every length-`n` extension of `c : Fin k → Fin b` is admissible for the `k`-shifted hole
sequence. -/
theorem card_survivorWordsExt_le_shifted (ω : ℕ → Fin m → Fin b) {k : ℕ}
    (c : Fin k → Fin b) (n : ℕ) :
    (survivorWordsExt ω c n).card ≤ (survivorWords (fun j ↦ ω (k + j)) n).card := by
  refine Finset.card_le_card fun d hd ↦ ?_
  rw [mem_survivorWordsExt_iff, mem_survivorWords_iff] at hd; rw [mem_survivorWords_iff]; intro j hj
  have hsub : wordSubword (wordAppend c d) (k + j) m (by omega) = wordSubword d j m hj := by
    rw [wordSubword_wordAppend_right c d (by omega : k ≤ k + j) (by omega)]
    congr 2; omega
  rw [← hsub]; exact hd (k + j) (by omega)

/-- For `1 ≤ m ≤ n`, `(survivorWordsExt ω c n).card` is bounded above by `b^(m - 1)` times the
`(k + m - 1)`-shifted survivor count of length `n - (m - 1)`. -/
theorem card_survivorWordsExt_le_pow_mul_shifted (hm : 1 ≤ m) {n : ℕ} (hn : m ≤ n)
    (ω : ℕ → Fin m → Fin b) {k : ℕ} (c : Fin k → Fin b) :
    (survivorWordsExt ω c n).card ≤
      b ^ (m - 1) * (survivorWords (fun j ↦ ω (k + (m - 1) + j)) (n - (m - 1))).card := by
  classical
  let τ := fun j ↦ ω (k + (m - 1) + j)
  let join : (Fin (m - 1) → Fin b) × (Fin (n - (m - 1)) → Fin b) → (Fin n → Fin b) :=
    fun p i ↦ wordAppend p.1 p.2 ⟨i.1, by omega⟩
  have hsub : survivorWordsExt ω c n ⊆
      (Finset.univ ×ˢ survivorWords τ (n - (m - 1))).image join := by
    intro d hd; rw [mem_survivorWordsExt_iff, mem_survivorWords_iff] at hd
    refine Finset.mem_image.mpr ⟨(wordSubword d 0 (m - 1) (by omega),
      wordSubword d (m - 1) (n - (m - 1)) (by omega)),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_survivorWords_iff _ _).mpr fun j hj ↦ ?_⟩,
      funext fun i ↦ ?_⟩
    · rw [← show wordSubword (wordAppend c d) (k + (m - 1) + j) m (by omega) =
          wordSubword (wordSubword d (m - 1) (n - (m - 1)) (by omega)) j m hj from funext fun l ↦ by
        simp only [wordSubword_apply]; rw [wordAppend_apply_ge c d (by omega) (by omega)]
        exact congrArg d (Fin.ext (by simp; omega))]
      exact hd (k + (m - 1) + j) (by omega)
    · by_cases hi : i.1 < m - 1
      · simp [join, wordAppend_apply_lt _ _ hi]
      · dsimp only [join]; rw [wordAppend_apply_ge (wordSubword d 0 (m - 1) (by omega)) _
          (by omega) (by omega), wordSubword_apply]; exact congrArg d (Fin.ext (by simp; omega))
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by
    simp [Finset.card_product, τ]))

/-- For `3 ≤ b`, `1 ≤ m`, and `c ∈ survivorWords ω k`, the `(k + m - 1)`-shifted survivor count of
length `n - (m - 1)` is bounded above by `(survivorWordsExt ω c n).card`. -/
theorem le_card_survivorWordsExt_shifted_pred (hb : 3 ≤ b) (hm : 1 ≤ m) (n : ℕ)
    {ω : ℕ → Fin m → Fin b} {k : ℕ} {c : Fin k → Fin b} (hc : c ∈ survivorWords ω k) :
    (survivorWords (fun j ↦ ω (k + (m - 1) + j)) (n - (m - 1))).card ≤
      (survivorWordsExt ω c n).card := by
  have hex : ∀ i : Fin (m - 1), ∃ a : Fin b,
      (∀ hki : m ≤ k + i.1 + 1, a ≠ ω (k + i.1 + 1 - m) ⟨m - 1, by omega⟩) ∧
        a ≠ ω (k + i.1) ⟨0, by omega⟩ := fun i ↦ by
    let a₁ : Fin b :=
      if hki : m ≤ k + i.1 + 1 then ω (k + i.1 + 1 - m) ⟨m - 1, by omega⟩ else ⟨0, by omega⟩
    have hcard : 1 < (Finset.univ.erase (ω (k + i.1) ⟨0, by omega⟩)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨a, ha₂, ha₁⟩ := Finset.exists_mem_ne hcard a₁
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha₂
    exact ⟨a, fun hki ↦ by simpa [a₁, hki] using ha₁, ha₂⟩
  choose u hu₁ hu₂ using hex
  let φ : (Fin (n - (m - 1)) → Fin b) → (Fin n → Fin b) :=
    fun d i ↦ wordAppend u d ⟨i.1, by omega⟩
  have hφ_inj : Function.Injective φ := fun d₁ d₂ h ↦ funext fun j ↦ by
    have hv := congr_fun h ⟨(m - 1) + j.1, by omega⟩; dsimp only [φ] at hv
    rw [wordAppend_apply_ge u d₁ (by omega) (by omega),
      wordAppend_apply_ge u d₂ (by omega) (by omega)] at hv; simpa using hv
  refine Finset.card_le_card_of_injOn φ (fun d hd ↦ ?_) fun d₁ _ d₂ _ h ↦ hφ_inj h
  rw [Finset.mem_coe, mem_survivorWords_iff] at hd
  rw [Finset.mem_coe, mem_survivorWordsExt_iff, mem_survivorWords_iff]; intro s hs
  by_cases hsk : s + m ≤ k
  · rw [wordSubword_wordAppend_left c (φ d) hsk]; exact (mem_survivorWords_iff ω c).mp hc s hsk
  · by_cases hsk' : s < k
    · intro heq; have him : s + (m - 1) - k < m - 1 := by omega
      have hidx : (⟨s + (m - 1) - k, him⟩ : Fin (m - 1)).1 = s + (m - 1) - k := rfl
      have hu := hu₁ ⟨s + (m - 1) - k, him⟩ (by rw [hidx]; omega)
      rw [hidx, show k + (s + (m - 1) - k) + 1 - m = s by omega] at hu
      refine hu (Eq.symm ?_ |>.trans (congr_fun heq ⟨m - 1, by omega⟩))
      simp only [wordSubword_apply]; rw [wordAppend_apply_ge c (φ d) (by omega) (by omega)]
      simpa [φ] using wordAppend_apply_lt u d him
    · by_cases hsm : s < k + (m - 1)
      · intro heq; have him : s - k < m - 1 := by omega
        have hidx : (⟨s - k, him⟩ : Fin (m - 1)).1 = s - k := rfl
        have hu := hu₂ ⟨s - k, him⟩; rw [hidx, show k + (s - k) = s by omega] at hu
        refine hu (Eq.symm ?_ |>.trans (congr_fun heq ⟨0, by omega⟩))
        simp only [wordSubword_apply]; rw [wordAppend_apply_ge c (φ d) (by omega) (by omega)]
        simpa [φ] using wordAppend_apply_lt u d him
      · rw [show wordSubword (wordAppend c (φ d)) s m hs =
            wordSubword d (s - (k + (m - 1))) m (by omega) from funext fun j ↦ by
          simp only [wordSubword_apply]; rw [wordAppend_apply_ge c (φ d) (by omega) (by omega)]
          dsimp only [φ]; rw [wordAppend_apply_ge u d (by omega) (by omega)]
          exact congrArg d (Fin.ext (by simp; omega))]
        have hd' := hd (s - (k + (m - 1))) (by omega)
        rwa [show k + (m - 1) + (s - (k + (m - 1))) = s by omega] at hd'

private lemma card_survivorWords_shifted_le (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    (survivorWords (fun j ↦ ω (j + 1)) k).card ≤ (survivorWords ω (k + 1)).card := by
  let a : Fin b := if (ω 0 ⟨0, by omega⟩).1 = 0 then ⟨1, hb⟩ else ⟨0, by omega⟩
  have ha : a ≠ ω 0 ⟨0, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h
    by_cases h0 : (ω 0 ⟨0, by omega⟩).1 = 0 <;> simp [a, h0] at hv; exact h0 hv.symm
  let φ : (Fin k → Fin b) → (Fin (k + 1) → Fin b) :=
    fun d i ↦ wordAppend (fun _ : Fin 1 ↦ a) d ⟨i.1, by omega⟩
  have hφ_inj : Function.Injective φ := fun d₁ d₂ h ↦ funext fun j ↦ by
    have hv := congr_fun h ⟨1 + j.1, by omega⟩; dsimp only [φ] at hv
    rw [wordAppend_apply_ge (fun _ ↦ a) d₁ (by omega) (by omega),
      wordAppend_apply_ge (fun _ ↦ a) d₂ (by omega) (by omega)] at hv; simpa using hv
  refine Finset.card_le_card_of_injOn φ (fun d hd ↦ ?_) fun d₁ _ d₂ _ h ↦ hφ_inj h
  rw [Finset.mem_coe, mem_survivorWords_iff] at hd ⊢; intro s hs
  by_cases hs0 : s = 0
  · subst hs0; intro heq; exact ha (by
      simpa [φ] using (wordAppend_apply_lt (fun _ : Fin 1 ↦ a) d (by omega : 0 < 1)).symm.trans
        (congr_fun heq ⟨0, by omega⟩))
  · rw [show wordSubword (φ d) s m hs = wordSubword d (s - 1) m (by omega) from funext fun j ↦ by
      simp only [wordSubword_apply, φ]; rw [wordAppend_apply_ge (fun _ ↦ a) d (by omega) (by omega)]
      exact congrArg d (Fin.ext (by simp; omega))]
    have hd' := hd (s - 1) (by omega); rwa [show s - 1 + 1 = s by omega] at hd'

/-- Quasi-multiplicativity of `survivorWordsExt`: for `3 ≤ b`, `1 ≤ m ≤ n`, and
`c ∈ survivorWords ω k`, `|Σ_{n-m}^{shift^{k+m} ω}| ≤ |Σ_{k+n}^ω(c)| ≤ |Σ_n^{shift^k ω}|`. -/
theorem card_survivorWordsExt_bounds (hb : 3 ≤ b) (hm : 1 ≤ m) {n : ℕ} (hn : m ≤ n)
    {ω : ℕ → Fin m → Fin b} {k : ℕ} {c : Fin k → Fin b} (hc : c ∈ survivorWords ω k) :
    (survivorWords (fun j ↦ ω (k + m + j)) (n - m)).card ≤ (survivorWordsExt ω c n).card ∧
      (survivorWordsExt ω c n).card ≤ (survivorWords (fun j ↦ ω (k + j)) n).card := by
  refine ⟨?_, card_survivorWordsExt_le_shifted ω c n⟩
  have h1 := card_survivorWords_shifted_le (by omega : 2 ≤ b) hm
    (fun j ↦ ω (k + (m - 1) + j)) (n - m)
  have h1_eq : (fun j ↦ ω (k + m + j)) = fun j ↦ ω (k + (m - 1) + (j + 1)) :=
    funext fun j ↦ by congr 1; omega
  have h2_eq : n - m + 1 = n - (m - 1) := by omega
  exact (h1_eq ▸ h1).trans (h2_eq ▸ le_card_survivorWordsExt_shifted_pred hb hm n hc)

private lemma card_survivorWordsExt_pos (hb : 2 ≤ b) (hm : 1 ≤ m)
    {ω : ℕ → Fin m → Fin b} {k : ℕ} {c : Fin k → Fin b} (hc : c ∈ survivorWords ω k) (n : ℕ) :
    1 ≤ (survivorWordsExt ω c n).card := by
  obtain ⟨x, hx, hx_pre⟩ := exists_mem_symbolicSurvivor_prefixWord hb hm hc
  refine Finset.card_pos.mpr ⟨subword x k n, (mem_survivorWordsExt_iff ω c _).mpr ?_⟩
  have happ : wordAppend c (subword x k n) = prefixWord (k + n) x := funext fun i ↦ by
    by_cases hi : i.1 < k
    · rw [wordAppend_apply_lt c _ hi, ← hx_pre]; rfl
    · rw [wordAppend_apply_ge c _ (by omega) i.2, subword_apply, prefixWord_apply]
      exact congrArg x (by simp; omega)
  rw [happ]; exact prefixWord_mem_survivorWords hx (k + n)

/-- Key counting estimate comparing `|Σ_{k+n}|` with `|Σ_k| * |Σ_{k+n}(c)|` up to `b^(m-1)` for all
`n : ℕ`, `k : ℕ`, `c ∈ survivorWords ω k`, `3 ≤ b`, and `1 ≤ m`. -/
theorem card_survivorWordsExt_key_estimate (hb : 3 ≤ b) (hm : 1 ≤ m) {n : ℕ}
    {ω : ℕ → Fin m → Fin b} {k : ℕ} {c : Fin k → Fin b} (hc : c ∈ survivorWords ω k) :
    (survivorWords ω (k + n)).card ≤
        b ^ (m - 1) * (survivorWords ω k).card * (survivorWordsExt ω c n).card ∧
      (survivorWords ω k).card * (survivorWordsExt ω c n).card ≤
        b ^ (m - 1) * (survivorWords ω (k + n)).card := by
  by_cases hn : m ≤ n
  · set τ : ℕ → Fin m → Fin b := fun j ↦ ω (k + (m - 1) + j)
    have hlow : ∀ c' ∈ survivorWords ω k,
        (survivorWords τ (n - (m - 1))).card ≤ (survivorWordsExt ω c' n).card :=
      fun c' hc' ↦ le_card_survivorWordsExt_shifted_pred hb hm n hc'
    have hup : ∀ c' ∈ survivorWords ω k,
        (survivorWordsExt ω c' n).card ≤ b ^ (m - 1) * (survivorWords τ (n - (m - 1))).card :=
      fun c' _ ↦ card_survivorWordsExt_le_pow_mul_shifted hm hn ω c'
    have hsum_low : (survivorWords ω k).card * (survivorWords τ (n - (m - 1))).card ≤
        (survivorWords ω (k + n)).card := by
      rw [card_survivorWords_add_eq_sum_ext ω k n]
      simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hlow
    have hsum_up : (survivorWords ω (k + n)).card ≤
        b ^ (m - 1) * (survivorWords ω k).card * (survivorWords τ (n - (m - 1))).card := by
      rw [card_survivorWords_add_eq_sum_ext ω k n]
      exact (Finset.sum_le_sum hup).trans_eq (by simp [Finset.sum_const, smul_eq_mul]; ring)
    exact ⟨hsum_up.trans (Nat.mul_le_mul_left _ (hlow c hc)),
      (Nat.mul_le_mul_left _ (hup c hc)).trans
        (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hsum_low)⟩
  · have hpow : b ^ n ≤ b ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hadd := card_survivorWords_add_bounds hm ω k n
    have hext_lo : 1 ≤ (survivorWordsExt ω c n).card :=
      card_survivorWordsExt_pos (by omega) hm hc n
    have hext_hi : (survivorWordsExt ω c n).card ≤ b ^ n :=
      (Finset.card_le_univ _).trans_eq (by simp)
    have hcard_le : (survivorWords ω k).card ≤ (survivorWords ω (k + n)).card :=
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))).trans hadd.1
    refine ⟨?_, ?_⟩
    · calc (survivorWords ω (k + n)).card ≤ b ^ n * (survivorWords ω k).card := hadd.2
        _ ≤ b ^ (m - 1) * (survivorWords ω k).card := Nat.mul_le_mul_right _ hpow
        _ ≤ b ^ (m - 1) * (survivorWords ω k).card * (survivorWordsExt ω c n).card :=
            Nat.le_mul_of_pos_right _ hext_lo
    · calc (survivorWords ω k).card * (survivorWordsExt ω c n).card
          ≤ (survivorWords ω k).card * b ^ (m - 1) :=
            Nat.mul_le_mul_left _ (hext_hi.trans hpow)
        _ = b ^ (m - 1) * (survivorWords ω k).card := Nat.mul_comm _ _
        _ ≤ b ^ (m - 1) * (survivorWords ω (k + n)).card := Nat.mul_le_mul_left _ hcard_le

/-- Sub- and super-multiplicative bounds on `(survivorWords ω (k + n)).card`. -/
theorem card_survivorWords_add_bounds_shifted (hb : 3 ≤ b) (hm : 1 ≤ m) {n : ℕ} (hn : m ≤ n)
    (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    (survivorWords ω k).card * (survivorWords (fun j ↦ ω (k + m + j)) (n - m)).card ≤
        (survivorWords ω (k + n)).card ∧
      (survivorWords ω (k + n)).card ≤
        (survivorWords ω k).card * (survivorWords (fun j ↦ ω (k + j)) n).card := by
  rw [card_survivorWords_add_eq_sum_ext ω k n]
  exact ⟨by simpa [Finset.sum_const, smul_eq_mul] using
      Finset.sum_le_sum fun c hc ↦ (card_survivorWordsExt_bounds hb hm hn hc).1,
    by simpa [Finset.sum_const, smul_eq_mul] using
      Finset.sum_le_sum fun c _ ↦ card_survivorWordsExt_le_shifted ω c n⟩

end QuasiMultiplicative

/-! ### De Bruijn transition matrix and matrix-product counting formula -/

section MatrixCounting
variable {b m : ℕ}

/-- The De Bruijn adjacency matrix associated with forbidden block `d : Fin m → Fin b`. -/
def transitionMatrix (d : Fin m → Fin b) :
    Matrix (Fin (m - 1) → Fin b) (Fin (m - 1) → Fin b) ℝ :=
  Matrix.of fun u v ↦ ∑ w : Fin m → Fin b,
    if w ≠ d ∧ (∀ i : Fin (m - 1), w ⟨i.1, by omega⟩ = u i) ∧
        (∀ i : Fin (m - 1), w ⟨i.1 + 1, by omega⟩ = v i)
    then 1 else 0

theorem transitionMatrix_def (d : Fin m → Fin b) :
    transitionMatrix d = Matrix.of fun u v ↦ ∑ w : Fin m → Fin b,
      if w ≠ d ∧ (∀ i : Fin (m - 1), w ⟨i.1, by omega⟩ = u i) ∧
          (∀ i : Fin (m - 1), w ⟨i.1 + 1, by omega⟩ = v i)
      then 1 else 0 := rfl

@[simp, grind =]
theorem transitionMatrix_apply (d : Fin m → Fin b) (u v : Fin (m - 1) → Fin b) :
    transitionMatrix d u v = ∑ w : Fin m → Fin b,
      if w ≠ d ∧ (∀ i : Fin (m - 1), w ⟨i.1, by omega⟩ = u i) ∧
          (∀ i : Fin (m - 1), w ⟨i.1 + 1, by omega⟩ = v i)
      then 1 else 0 := rfl

/-- Every entry of `transitionMatrix d` is nonnegative. -/
theorem transitionMatrix_apply_nonneg (d : Fin m → Fin b) (u v : Fin (m - 1) → Fin b) :
    0 ≤ transitionMatrix d u v := by
  rw [transitionMatrix_apply]; exact Finset.sum_nonneg fun w _ ↦ by split_ifs <;> positivity

/-- For `2 ≤ m`, `transitionMatrix d u v` is `1` iff `u` and `v` overlap on `m - 2` digits and
their merged length-`m` word differs from `d`, and `0` otherwise. -/
theorem transitionMatrix_apply_of_two_le (hm : 2 ≤ m) (d : Fin m → Fin b)
    (u v : Fin (m - 1) → Fin b) :
    transitionMatrix d u v =
      if (∀ i : Fin (m - 2), u ⟨i.1 + 1, by omega⟩ = v ⟨i.1, by omega⟩) ∧
          (fun i : Fin m ↦ if hi : i.1 < m - 1 then u ⟨i.1, hi⟩ else v ⟨m - 2, by omega⟩) ≠ d
      then 1 else 0 := by
  classical
  let w₀ : Fin m → Fin b :=
    fun i ↦ if hi : i.1 < m - 1 then u ⟨i.1, hi⟩ else v ⟨m - 2, by omega⟩
  have huniq : ∀ w : Fin m → Fin b,
      (w ≠ d ∧ (∀ i : Fin (m - 1), w ⟨i.1, by omega⟩ = u i) ∧
        (∀ i : Fin (m - 1), w ⟨i.1 + 1, by omega⟩ = v i)) ↔
      (w = w₀ ∧ (∀ i : Fin (m - 2), u ⟨i.1 + 1, by omega⟩ = v ⟨i.1, by omega⟩) ∧ w₀ ≠ d) := by
    intro w; refine ⟨fun ⟨hwd, hu, hv⟩ ↦ ?_, fun ⟨hww₀, hov, hne⟩ ↦ ?_⟩
    · have hww₀ : w = w₀ := funext fun i ↦ by
        by_cases hi : i.1 < m - 1
        · simp only [w₀, hi, ↓reduceDIte]; exact hu ⟨i.1, hi⟩
        · rw [← show (⟨(m - 2) + 1, by omega⟩ : Fin m) = i from Fin.ext (by simp; omega),
            hv ⟨m - 2, by omega⟩]; simp [w₀, show ¬ (m - 2 + 1 < m - 1) by omega]
      exact ⟨hww₀, fun i ↦ by rw [← hu ⟨i.1 + 1, by omega⟩, ← hv ⟨i.1, by omega⟩], hww₀ ▸ hwd⟩
    · subst hww₀; refine ⟨hne, fun i ↦ by simp [w₀, i.2], fun i ↦ ?_⟩
      by_cases hi : i.1 + 1 < m - 1
      · simp only [w₀, hi, ↓reduceDIte]; exact hov ⟨i.1, by omega⟩
      · rw [show i = ⟨m - 2, by omega⟩ from Fin.ext (by simp; omega)]
        simp [w₀, show ¬ ((m - 2) + 1 < m - 1) by omega]
  rw [transitionMatrix_apply]; simp_rw [huniq]
  by_cases hc : (∀ i : Fin (m - 2), u ⟨i.1 + 1, by omega⟩ = v ⟨i.1, by omega⟩) ∧ w₀ ≠ d <;>
    simp [hc, w₀]

/-- For `2 ≤ m`, every entry of `transitionMatrix d` is `0` or `1`. -/
theorem transitionMatrix_apply_eq_zero_or_one (hm : 2 ≤ m) (d : Fin m → Fin b)
    (u v : Fin (m - 1) → Fin b) :
    transitionMatrix d u v = 0 ∨ transitionMatrix d u v = 1 := by
  rw [transitionMatrix_apply_of_two_le hm]; split_ifs <;> simp

private def wordPaths (ω : ℕ → Fin m → Fin b) (k : ℕ)
    (u v : Fin (m - 1) → Fin b) : Finset (Fin (k + (m - 1)) → Fin b) :=
  (survivorWords ω (k + (m - 1))).filter fun c ↦
    wordSubword c 0 (m - 1) (by omega) = u ∧ wordSubword c k (m - 1) (by omega) = v

private lemma prod_transitionMatrix_apply (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) (k : ℕ)
    (u v : Fin (m - 1) → Fin b) :
    (List.ofFn fun i : Fin k ↦ transitionMatrix (ω i.1)).prod u v =
      ((wordPaths ω k u v).card : ℝ) := by
  classical
  induction k generalizing u v with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, wordPaths,
      survivorWords_eq_univ_of_lt ω (by omega : 0 + (m - 1) < m), Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      rw [show (Finset.univ.filter fun c : Fin (0 + (m - 1)) → Fin b ↦
          wordSubword c 0 (m - 1) (by omega) = u ∧ wordSubword c 0 (m - 1) (by omega) = u) =
          {fun i ↦ u ⟨i.1, by omega⟩} by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_self,
          Finset.mem_singleton]
        exact ⟨fun h ↦ funext fun i ↦ by simpa using congr_fun h ⟨i.1, by omega⟩,
          by rintro rfl; ext; simp⟩, Finset.card_singleton]; simp
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ h ↦
        huv (h.1.symm.trans h.2))]; simp [huv]
  | succ k ih =>
    rw [show (List.ofFn fun i : Fin (k + 1) ↦ transitionMatrix (ω i.1)) =
        (List.ofFn fun i : Fin k ↦ transitionMatrix (ω i.1)) ++ [transitionMatrix (ω k)] by
      rw [List.ofFn_succ', List.concat_eq_append]; simp,
      List.prod_append, List.prod_singleton, Matrix.mul_apply]
    let stepSet (z : Fin (m - 1) → Fin b) : Finset (Fin m → Fin b) := Finset.univ.filter fun w ↦
      w ≠ ω k ∧ (∀ i : Fin (m - 1), w ⟨i.1, by omega⟩ = z i) ∧
        (∀ i : Fin (m - 1), w ⟨i.1 + 1, by omega⟩ = v i)
    have hstep : ∀ z, transitionMatrix (ω k) z v = ((stepSet z).card : ℝ) := fun z ↦ by
      rw [transitionMatrix_apply, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp
    simp_rw [ih, hstep, ← Nat.cast_mul, ← Nat.cast_sum]; norm_cast
    let T := (Finset.univ : Finset (Fin (m - 1) → Fin b)).sigma fun z ↦
      wordPaths ω k u z ×ˢ stepSet z
    rw [← show T.card = ∑ z, (wordPaths ω k u z).card * (stepSet z).card by
      simp [T, Finset.card_sigma, Finset.card_product]]
    refine Finset.card_bij
      (fun p _ i ↦ if hi : i.1 < k + (m - 1) then p.2.1 ⟨i.1, hi⟩ else p.2.2 ⟨m - 1, by omega⟩)
      ?_ ?_ ?_
    · rintro ⟨z, ⟨c, w⟩⟩ hp
      simp only [T, Finset.mem_sigma, Finset.mem_univ, Finset.mem_product, true_and, wordPaths,
        Finset.mem_filter, stepSet] at hp
      rcases hp with ⟨⟨hc_surv, hc_u, hc_z⟩, ⟨hw_ne, hw_z, hw_v⟩⟩
      let c' : Fin (k + 1 + (m - 1)) → Fin b :=
        fun i ↦ if hi : i.1 < k + (m - 1) then c ⟨i.1, hi⟩ else w ⟨m - 1, by omega⟩
      have hcw : ∀ h : k + m ≤ k + 1 + (m - 1), wordSubword c' k m h = w := fun h ↦
        funext fun j ↦ by
          simp only [wordSubword_apply, c']; split_ifs with hj
          · exact (congr_fun hc_z ⟨j.1, by omega⟩).trans (hw_z ⟨j.1, by omega⟩).symm
          · exact congrArg w (Fin.ext (by simp; omega))
      simp only [wordPaths, Finset.mem_filter]
      refine ⟨(mem_survivorWords_iff ω c').mpr fun n hn ↦ ?_, funext fun j ↦ by
        simp only [wordSubword_apply, show 0 + j.1 < k + (m - 1) by omega, ↓reduceDIte]
        simpa [wordSubword_apply] using congr_fun hc_u j, funext fun i ↦ ?_⟩
      · by_cases hnk : n + m ≤ k + (m - 1)
        · rw [show wordSubword c' n m hn = wordSubword c n m hnk from funext fun j ↦ by
            simp [wordSubword_apply, c', show n + j.1 < k + (m - 1) by omega]]
          exact (mem_survivorWords_iff ω c).mp hc_surv n hnk
        · obtain rfl : n = k := (by omega)
          rw [hcw hn]; exact hw_ne
      · simp only [wordSubword_apply]; split_ifs with hi
        · exact (congrArg c (Fin.ext (by dsimp; omega))).trans
            ((congr_fun hc_z ⟨i.1 + 1, by omega⟩).trans
              ((hw_z ⟨i.1 + 1, by omega⟩).symm.trans (hw_v i)))
        · exact (congrArg w (Fin.ext (by simp; omega) :
            (⟨i.1 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩)).symm.trans (hw_v i)
    · rintro ⟨z₁, ⟨c₁, w₁⟩⟩ hp₁ ⟨z₂, ⟨c₂, w₂⟩⟩ hp₂ h
      simp only [T, Finset.mem_sigma, Finset.mem_univ, Finset.mem_product, true_and, wordPaths,
        Finset.mem_filter, stepSet] at hp₁ hp₂
      have hc : c₁ = c₂ := funext fun i ↦ by simpa [i.2] using congr_fun h ⟨i.1, by omega⟩
      have hz : z₁ = z₂ := by rw [← hp₁.1.2.2, ← hp₂.1.2.2, hc]
      have hw : w₁ = w₂ := funext fun j ↦ by
        by_cases hj : j.1 < m - 1
        · rw [hp₁.2.2.1 ⟨j.1, hj⟩, hp₂.2.2.1 ⟨j.1, hj⟩, hz]
        · rw [show j = ⟨m - 1, by omega⟩ from Fin.ext (by simp; omega)]
          simpa [show ¬ (k + (m - 1) < k + (m - 1)) by omega] using
            congr_fun h ⟨k + (m - 1), by omega⟩
      subst hz hc hw; rfl
    · rintro c' hc'; simp only [wordPaths, Finset.mem_filter] at hc'
      refine ⟨⟨wordSubword c' k (m - 1) (by omega), ⟨wordSubword c' 0 (k + (m - 1)) (by omega),
          wordSubword c' k m (by omega)⟩⟩, ?_, funext fun i ↦ ?_⟩
      · simp only [T, Finset.mem_sigma, Finset.mem_univ, Finset.mem_product, true_and, wordPaths,
          Finset.mem_filter, stepSet]
        refine ⟨⟨wordSubword_mem_survivorWords hc'.1 (by omega),
            by rw [wordSubword_wordSubword c' (by omega) (by omega)]; exact hc'.2.1,
            by rw [wordSubword_wordSubword c' (by omega) (by omega)]⟩,
          (mem_survivorWords_iff ω c').mp hc'.1 k (by omega), fun i ↦ by simp, fun i ↦ by
            simpa [wordSubword_apply, show (⟨k + (i.1 + 1), by omega⟩ : Fin (k + 1 + (m - 1))) =
              ⟨k + 1 + i.1, by omega⟩ from Fin.ext (by dsimp; omega)] using congr_fun hc'.2.2 i⟩
      · split_ifs
        · simp
        · rw [show i = ⟨k + (m - 1), by omega⟩ from Fin.ext (by simp; omega)]; simp

/-- Matrix-product counting formula for `survivorWords`: for `1 ≤ m` and `k : ℕ`,
`|Σ_{k + m - 1}^ω|` equals the sum of all entries of `∏_{i=0}^{k-1} transitionMatrix (ω i)`. -/
theorem card_survivorWords_eq_sum_prod (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    ((survivorWords ω (k + (m - 1))).card : ℝ) =
      ∑ u, ∑ v, (List.ofFn fun i : Fin k ↦ transitionMatrix (ω i.1)).prod u v := by
  classical
  simp_rw [prod_transitionMatrix_apply hm ω k]; norm_cast; symm
  let P := (Finset.univ : Finset ((Fin (m - 1) → Fin b) × (Fin (m - 1) → Fin b))).sigma
    fun p ↦ wordPaths ω k p.1 p.2
  rw [show (∑ u, ∑ v, (wordPaths ω k u v).card) = P.card by
    rw [Finset.card_sigma, ← Fintype.sum_prod_type']]
  refine Finset.card_bij (fun q _ ↦ q.2) ?_ ?_ ?_
  · rintro ⟨⟨_, _⟩, _⟩ hq
    simp only [P, Finset.mem_sigma, Finset.mem_univ, wordPaths, Finset.mem_filter, true_and] at hq
    exact hq.1
  · rintro ⟨⟨_, _⟩, _⟩ hq₁ ⟨⟨_, _⟩, _⟩ hq₂ h
    simp only [P, Finset.mem_sigma, Finset.mem_univ, wordPaths, Finset.mem_filter,
      true_and] at hq₁ hq₂
    dsimp only at h; subst h
    have hu := hq₁.2.1.symm.trans hq₂.2.1; have hv := hq₁.2.2.symm.trans hq₂.2.2
    subst hu hv; rfl
  · exact fun c hc ↦ ⟨⟨⟨wordSubword c 0 (m - 1) (by omega), wordSubword c k (m - 1) (by omega)⟩,
      c⟩, by simp [P, wordPaths, hc], rfl⟩

/-- Matrix-product counting formula indexed directly by word length `k ≥ m - 1`. -/
theorem card_survivorWords_eq_sum_prod_of_le (hm : 1 ≤ m) {k : ℕ} (hk : m - 1 ≤ k)
    (ω : ℕ → Fin m → Fin b) :
    ((survivorWords ω k).card : ℝ) =
      ∑ u, ∑ v, (List.ofFn fun i : Fin (k - (m - 1)) ↦ transitionMatrix (ω i.1)).prod u v := by
  have h := card_survivorWords_eq_sum_prod hm ω (k - (m - 1)); rwa [Nat.sub_add_cancel hk] at h

end MatrixCounting

/-! ### Progressively overlapping and totally distinct sequences, and sharp recurrences -/

section OverlapAndDistinct
variable {b m : ℕ}

/-- `ω` is progressively overlapping at `k` if for all `1 ≤ j ≤ min k (m - 1)`, the length-`(m - j)`
prefix of `ω k` equals the length-`(m - j)` suffix of `ω (k - j)`. -/
def IsProgressivelyOverlappingAt (ω : ℕ → Fin m → Fin b) (k : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ min k (m - 1) →
    ∀ i : ℕ, (hi : i < m - j) → ω k ⟨i, by omega⟩ = ω (k - j) ⟨j + i, by omega⟩

theorem isProgressivelyOverlappingAt_def (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    IsProgressivelyOverlappingAt ω k =
      (∀ j : ℕ, 1 ≤ j → j ≤ min k (m - 1) →
        ∀ i : ℕ, (hi : i < m - j) → ω k ⟨i, by omega⟩ = ω (k - j) ⟨j + i, by omega⟩) := rfl

@[simp, grind =]
theorem isProgressivelyOverlappingAt_iff (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    IsProgressivelyOverlappingAt ω k ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ min k (m - 1) →
        ∀ i : ℕ, (hi : i < m - j) → ω k ⟨i, by omega⟩ = ω (k - j) ⟨j + i, by omega⟩ := Iff.rfl

/-- `ω` is progressively overlapping if it is progressively overlapping at every position `k`. -/
def IsProgressivelyOverlapping (ω : ℕ → Fin m → Fin b) : Prop :=
  ∀ k : ℕ, IsProgressivelyOverlappingAt ω k

theorem isProgressivelyOverlapping_def (ω : ℕ → Fin m → Fin b) :
    IsProgressivelyOverlapping ω = (∀ k : ℕ, IsProgressivelyOverlappingAt ω k) := rfl

@[simp, grind =]
theorem isProgressivelyOverlapping_iff (ω : ℕ → Fin m → Fin b) :
    IsProgressivelyOverlapping ω ↔
      ∀ k : ℕ, 1 ≤ k → ∀ i : ℕ, (hi : i < m - 1) →
        ω k ⟨i, by omega⟩ = ω (k - 1) ⟨i + 1, by omega⟩ := by
  refine ⟨fun h k hk i hi ↦ by simpa [Nat.add_comm] using h k 1 le_rfl (le_min hk (by omega)) i hi,
    fun h k j hj hjm i hi ↦ ?_⟩
  induction j generalizing k i with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le (by omega : 1 ≤ j + 1) with hj1 | hj1
    · obtain rfl : j = 0 := (by omega)
      simpa [Nat.add_comm] using h k (by omega) i (by omega)
    · have hstep := h k (by omega) i (by omega)
      have hih := ih (k - 1) (by omega) (by omega) (i + 1) (by omega)
      rw [hstep, hih]; congr 1
      · omega
      · exact Fin.ext (by simp; omega)

/-- `ω` is totally distinct at `k` if for all `1 ≤ j ≤ min k (m - 1)`, the length-`(m - j)`
prefix of `ω k` differs from the length-`(m - j)` suffix of `ω (k - j)`. -/
def IsTotallyDistinctAt (ω : ℕ → Fin m → Fin b) (k : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ min k (m - 1) →
    ∃ i : ℕ, ∃ hi : i < m - j, ω k ⟨i, by omega⟩ ≠ ω (k - j) ⟨j + i, by omega⟩

theorem isTotallyDistinctAt_def (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    IsTotallyDistinctAt ω k =
      (∀ j : ℕ, 1 ≤ j → j ≤ min k (m - 1) →
        ∃ i : ℕ, ∃ hi : i < m - j, ω k ⟨i, by omega⟩ ≠ ω (k - j) ⟨j + i, by omega⟩) := rfl

@[simp, grind =]
theorem isTotallyDistinctAt_iff (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    IsTotallyDistinctAt ω k ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ min k (m - 1) →
        ∃ i : ℕ, ∃ hi : i < m - j, ω k ⟨i, by omega⟩ ≠ ω (k - j) ⟨j + i, by omega⟩ := Iff.rfl

/-- `ω` is totally distinct if it is totally distinct at every position `k`. -/
def IsTotallyDistinct (ω : ℕ → Fin m → Fin b) : Prop := ∀ k : ℕ, IsTotallyDistinctAt ω k

theorem isTotallyDistinct_def (ω : ℕ → Fin m → Fin b) :
    IsTotallyDistinct ω = (∀ k : ℕ, IsTotallyDistinctAt ω k) := rfl

@[simp, grind =]
theorem isTotallyDistinct_iff (ω : ℕ → Fin m → Fin b) :
    IsTotallyDistinct ω ↔ ∀ k : ℕ, 1 ≤ k → IsTotallyDistinctAt ω k :=
  ⟨fun h k _ ↦ h k, fun h k j hj hjm ↦ h k (by omega) j hj hjm⟩

/-- For `2 ≤ b` and `1 ≤ m`, the set of progressively overlapping sequences is uncountable. -/
theorem uncountable_isProgressivelyOverlapping (hb : 2 ≤ b) (hm : 1 ≤ m) :
    ¬ ({ω : ℕ → Fin m → Fin b | IsProgressivelyOverlapping ω}).Countable := by
  intro hcnt; let S : Set (ℕ → Fin m → Fin b) := {ω | IsProgressivelyOverlapping ω}
  have : Countable S := hcnt.to_subtype
  have : Nonempty S := ⟨⟨fun _ _ ↦ ⟨0, by omega⟩, fun _ _ _ _ _ _ ↦ rfl⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat S
  let d : ℕ → Fin b := fun n ↦ if ((f n).1 n ⟨0, hm⟩).1 = 0 then ⟨1, hb⟩ else ⟨0, by omega⟩
  let ω : ℕ → Fin m → Fin b := fun k j ↦ d (k + j.1)
  obtain ⟨n₀, hn₀⟩ := hf ⟨ω, (isProgressivelyOverlapping_iff ω).mpr fun k hk i hi ↦ by
    dsimp only [ω]; exact congrArg d (by omega)⟩
  have hval := congrArg (fun u : S ↦ (u.1 n₀ ⟨0, hm⟩).1) hn₀
  simp only [ω, Nat.add_zero] at hval
  by_cases h0 : ((f n₀).1 n₀ ⟨0, hm⟩).1 = 0 <;> simp [d, h0] at hval

/-- For `2 ≤ b` and `2 ≤ m`, the set of totally distinct sequences is uncountable. -/
theorem uncountable_isTotallyDistinct (hb : 2 ≤ b) (hm : 2 ≤ m) :
    ¬ ({ω : ℕ → Fin m → Fin b | IsTotallyDistinct ω}).Countable := by
  intro hcnt; let S : Set (ℕ → Fin m → Fin b) := {ω | IsTotallyDistinct ω}
  let mkTD (d : ℕ → Fin b) : ℕ → Fin m → Fin b := fun k p ↦
    if p.1 = m - 1 then d k else if (d (k - (m - 1 - p.1))).1 = 0 then ⟨1, hb⟩ else ⟨0, by omega⟩
  have hmkTD : ∀ d : ℕ → Fin b, mkTD d ∈ S := fun d k j hj hjm ↦ ⟨m - 1 - j, by omega, by
    simp only [mkTD, show m - 1 - j ≠ m - 1 by omega, ↓reduceIte,
      show j + (m - 1 - j) = m - 1 by omega, show m - 1 - (m - 1 - j) = j by omega]
    intro heq; have hv := congrArg Fin.val heq
    by_cases h0 : (d (k - j)).1 = 0 <;> simp [h0] at hv; exact h0 hv.symm⟩
  have : Countable S := hcnt.to_subtype
  have : Nonempty S := ⟨⟨mkTD (fun _ ↦ ⟨0, by omega⟩), hmkTD _⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat S
  let d : ℕ → Fin b := fun n ↦
    if ((f n).1 n ⟨m - 1, by omega⟩).1 = 0 then ⟨1, hb⟩ else ⟨0, by omega⟩
  obtain ⟨n₀, hn₀⟩ := hf ⟨mkTD d, hmkTD d⟩
  have hval := congrArg (fun u : S ↦ (u.1 n₀ ⟨m - 1, by omega⟩).1) hn₀
  simp only [mkTD, ↓reduceIte] at hval
  by_cases h0 : ((f n₀).1 n₀ ⟨m - 1, by omega⟩).1 = 0 <;> simp [d, h0] at hval

/-- Non-tautology witness: for `2 ≤ b` and `2 ≤ m`, not every sequence is progressively
overlapping. -/
theorem exists_not_isProgressivelyOverlapping (hb : 2 ≤ b) (hm : 2 ≤ m) :
    ∃ ω : ℕ → Fin m → Fin b, ¬ IsProgressivelyOverlapping ω :=
  ⟨fun k _ ↦ if k = 0 then ⟨0, by omega⟩ else ⟨1, hb⟩, fun h ↦ by
    have hv := congrArg Fin.val ((isProgressivelyOverlapping_iff _).mp h 1 le_rfl 0 (by omega))
    simp at hv⟩

/-- Non-tautology witness: for `2 ≤ b` and `2 ≤ m`, not every sequence is totally distinct. -/
theorem exists_not_isTotallyDistinct (hb : 2 ≤ b) (hm : 2 ≤ m) :
    ∃ ω : ℕ → Fin m → Fin b, ¬ IsTotallyDistinct ω :=
  ⟨fun _ _ ↦ ⟨0, by omega⟩, fun h ↦
    (h 1 1 le_rfl (le_min le_rfl (by omega))).choose_spec.choose_spec rfl⟩

private def upperPart (ω : ℕ → Fin m → Fin b) (k : ℕ) (j : Fin m) :
    Finset (Fin (k + m) → Fin b) :=
  (survivorWords ω (k + m)).filter fun w ↦
    w ⟨k + j.1, by omega⟩ ≠ ω k j ∧ ∀ l : Fin m, j < l → w ⟨k + l.1, by omega⟩ = ω k l

private lemma card_survivorWords_eq_sum_upperPart (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    (survivorWords ω (k + m)).card = ∑ j : Fin m, (upperPart ω k j).card := by
  classical
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) (upperPart ω k) := by
    intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂; simp only [upperPart, Finset.mem_filter] at hw₁ hw₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hw₂.2.1 (hw₁.2.2 j₂ hlt)
    · exact hw₁.2.1 (hw₂.2.2 j₁ hgt)
  rw [← show (Finset.univ : Finset (Fin m)).biUnion (upperPart ω k) = survivorWords ω (k + m) by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, upperPart, Finset.mem_filter]
    refine ⟨fun ⟨_, hw, _⟩ ↦ hw, fun hw ↦ ?_⟩
    have hne : wordSubword w k m le_rfl ≠ ω k := (mem_survivorWords_iff ω w).mp hw k le_rfl
    let S : Finset (Fin m) := Finset.univ.filter fun l ↦ w ⟨k + l.1, by omega⟩ ≠ ω k l
    have hS : S.Nonempty := by
      by_contra hneS
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hneS
      exact hne (funext fun l ↦ by simpa using hneS (Finset.mem_univ l))
    exact ⟨S.max' hS, hw, (Finset.mem_filter.mp (S.max'_mem hS)).2, fun l hl ↦ by
      by_contra hnl; exact hl.not_ge (Finset.le_max' S l (Finset.mem_filter.mpr ⟨by simp, hnl⟩))⟩,
    Finset.card_biUnion hdisj]

/-- Universal upper recurrence bound: `|Σ_{k+m}| ≤ (b - 1) ∑_{j=0}^{m-1} |Σ_{k+j}|`. -/
theorem card_survivorWords_add_le_upper (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    (survivorWords ω (k + m)).card ≤
      (b - 1) * ∑ j ∈ Finset.range m, (survivorWords ω (k + j)).card := by
  classical
  rw [card_survivorWords_eq_sum_upperPart, Finset.sum_range, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let φ : (Fin (k + m) → Fin b) → (Fin (k + j.1) → Fin b) × Fin b :=
    fun w ↦ (wordSubword w 0 (k + j.1) (by omega), w ⟨k + j.1, by omega⟩)
  have hle := Finset.card_le_card_of_injOn φ (s := ↑(upperPart ω k j))
      (t := ↑(survivorWords ω (k + j.1) ×ˢ Finset.univ.erase (ω k j))) (fun w hw ↦ by
    simp only [Finset.mem_coe, upperPart, Finset.mem_filter] at hw
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, φ]
    exact ⟨wordSubword_mem_survivorWords hw.1 (by omega), hw.2.1⟩) (fun w₁ hw₁ w₂ hw₂ heq ↦ by
    simp only [upperPart, Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
    funext i; rcases lt_trichotomy i.1 (k + j.1) with hlt | hEq | hgt
    · simpa [φ, wordSubword_apply] using congr_fun (congrArg Prod.fst heq) ⟨i.1, hlt⟩
    · rw [show i = ⟨k + j.1, by omega⟩ from Fin.ext hEq]; exact congrArg Prod.snd heq
    · let l : Fin m := ⟨i.1 - k, by omega⟩
      have hi : i = ⟨k + l.1, by omega⟩ := Fin.ext (by simp [l]; omega)
      rw [hi, hw₁.2.2 l (Fin.lt_def.mpr (by simp [l]; omega)),
        hw₂.2.2 l (Fin.lt_def.mpr (by simp [l]; omega))])
  exact hle.trans_eq (by simp [Finset.card_product, Finset.card_erase_of_mem, mul_comm])

/-- Sharp upper recurrence equality when `ω` is progressively overlapping at position `k`. -/
theorem card_survivorWords_add_eq_of_isProgressivelyOverlappingAt (hm : 1 ≤ m)
    {ω : ℕ → Fin m → Fin b} {k : ℕ} (hpo : IsProgressivelyOverlappingAt ω k) :
    (survivorWords ω (k + m)).card =
      (b - 1) * ∑ j ∈ Finset.range m, (survivorWords ω (k + j)).card := by
  classical
  refine le_antisymm (card_survivorWords_add_le_upper ω k) ?_
  rw [card_survivorWords_eq_sum_upperPart, Finset.sum_range, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let ψ : (Fin (k + j.1) → Fin b) × Fin b → (Fin (k + m) → Fin b) := fun p i ↦
    if hi : i.1 < k + j.1 then p.1 ⟨i.1, hi⟩
    else if i.1 = k + j.1 then p.2 else ω k ⟨i.1 - k, by omega⟩
  have hge := Finset.card_le_card_of_injOn ψ (s := ↑(survivorWords ω (k + j.1) ×ˢ
      Finset.univ.erase (ω k j))) (t := upperPart ω k j) (fun ⟨c, a⟩ hca ↦ by
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_erase, Finset.mem_univ,
      and_true] at hca
    rcases hca with ⟨hc, ha⟩; simp only [upperPart, Finset.mem_coe, Finset.mem_filter]
    refine ⟨(mem_survivorWords_iff ω _).mpr fun n hn ↦ ?_, by simpa [ψ] using ha, fun l hl ↦ by
      simp only [ψ, show ¬ (k + l.1 < k + j.1) by omega, show k + l.1 ≠ k + j.1 by omega,
        ↓reduceDIte]; exact congrArg (ω k) (Fin.ext (by simp))⟩
    by_cases hnj : n + m ≤ k + j.1
    · rw [show wordSubword (ψ (c, a)) n m hn = wordSubword c n m hnj from funext fun i ↦ by
        simp [wordSubword_apply, ψ, show n + i.1 < k + j.1 by omega]]
      exact (mem_survivorWords_iff ω c).mp hc n hnj
    · by_cases hnk : n = k
      · subst hnk; intro heq
        exact ha ((by simp [wordSubword_apply, ψ] :
          wordSubword (ψ (c, a)) n m hn j = a).symm.trans (congr_fun heq j))
      · have hpo_eq := hpo (k - n) (by omega) (le_min (by omega) (by omega)) j.1 (by omega)
        intro heq; have hv := congr_fun heq ⟨(k - n) + j.1, by omega⟩
        simp only [wordSubword_apply, ψ, show n + (k - n + j.1) = k + j.1 by omega,
          lt_irrefl, ↓reduceDIte] at hv
        rw [show k - (k - n) = n by omega] at hpo_eq; exact ha (hv.trans hpo_eq.symm))
    (fun ⟨c₁, a₁⟩ _ ⟨c₂, a₂⟩ _ heq ↦ Prod.ext (funext fun i ↦ by
      simpa [ψ, i.2] using congr_fun heq ⟨i.1, by omega⟩)
      (by simpa [ψ] using congr_fun heq ⟨k + j.1, by omega⟩))
  exact (show (b - 1) * (survivorWords ω (k + j.1)).card = _ by
    simp [Finset.card_product, Finset.card_erase_of_mem, mul_comm]).trans_le hge

private def lowerHoleWords (ω : ℕ → Fin m → Fin b) (k : ℕ) : Finset (Fin (k + m) → Fin b) :=
  (survivorWords ω k).image (fun c ↦ wordAppend c (ω k))

private def lowerExtWords (ω : ℕ → Fin m → Fin b) (k : ℕ) : Finset (Fin (k + m) → Fin b) :=
  Finset.univ.filter fun w ↦ wordSubword w 0 (k + m - 1) (by omega) ∈ survivorWords ω (k + m - 1)

private lemma card_lowerHoleWords (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    (lowerHoleWords ω k).card = (survivorWords ω k).card :=
  Finset.card_image_of_injective _ fun _ _ h ↦ (wordAppend_eq_iff.mp h).1

private lemma card_lowerExtWords (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    (lowerExtWords ω k).card = b * (survivorWords ω (k + m - 1)).card := by
  classical
  rw [mul_comm, ← show (survivorWords ω (k + m - 1) ×ˢ
      (Finset.univ : Finset (Fin 1 → Fin b))).card = (survivorWords ω (k + m - 1)).card * b by simp]
  symm; refine Finset.card_bij (fun p _ i ↦ wordAppend p.1 p.2 ⟨i.1, by omega⟩) ?_ ?_ ?_
  · rintro ⟨c, d⟩ hp
    rw [Finset.mem_product] at hp; rw [lowerExtWords, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    rw [show wordSubword (fun i : Fin (k + m) ↦ wordAppend c d ⟨i.1, by omega⟩) 0 (k + m - 1)
        (by omega) = c from funext fun (i : Fin (k + m - 1)) ↦ by
      simp only [wordSubword_apply, Nat.zero_add]; exact wordAppend_apply_lt c d i.2]
    exact hp.1
  · rintro ⟨c₁, d₁⟩ _ ⟨c₂, d₂⟩ _ h
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · simpa [wordAppend_apply_lt _ _ i.2] using congr_fun h ⟨i.1, by omega⟩
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      have h1 := wordAppend_apply_ge c₁ d₁ (by omega : k + m - 1 ≤ k + m - 1) (by omega)
      have h2 := wordAppend_apply_ge c₂ d₂ (by omega : k + m - 1 ≤ k + m - 1) (by omega)
      simpa [h1, h2] using congr_fun h ⟨k + m - 1, by omega⟩
  · intro w hw; rw [lowerExtWords, Finset.mem_filter] at hw
    refine ⟨(wordSubword w 0 (k + m - 1) (by omega), fun _ ↦ w ⟨k + m - 1, by omega⟩),
      Finset.mem_product.mpr ⟨hw.2, Finset.mem_univ _⟩, funext fun i ↦ ?_⟩
    by_cases hi : i.1 < k + m - 1
    · simpa using wordAppend_apply_lt (wordSubword w 0 (k + m - 1) (by omega))
        (fun _ : Fin 1 ↦ w ⟨k + m - 1, by omega⟩) hi
    · rw [wordAppend_apply_ge (wordSubword w 0 (k + m - 1) (by omega))
        (fun _ : Fin 1 ↦ w ⟨k + m - 1, by omega⟩) (by omega) (by omega)]
      exact congrArg w (Fin.ext (by simp; omega))

private lemma disjoint_lowerHoleWords_survivorWords (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    Disjoint (lowerHoleWords ω k) (survivorWords ω (k + m)) := by
  rw [Finset.disjoint_left]; intro w hw₁ hw₂
  rw [lowerHoleWords, Finset.mem_image] at hw₁; obtain ⟨c, _, rfl⟩ := hw₁
  exact (mem_survivorWords_iff ω _).mp hw₂ k le_rfl (funext fun j ↦ by
    rw [wordSubword_apply, wordAppend_apply_ge c (ω k) (by omega) (by omega)]
    exact congrArg (ω k) (Fin.ext (by simp)))

private lemma lowerExtWords_subset_union (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    lowerExtWords ω k ⊆ lowerHoleWords ω k ∪ survivorWords ω (k + m) := by
  intro w hw; rw [Finset.mem_union]
  by_cases hsurv : w ∈ survivorWords ω (k + m)
  · exact Or.inr hsurv
  · refine Or.inl ?_; rw [lowerExtWords, Finset.mem_filter] at hw
    have hpre : wordSubword w 0 k (by omega) ∈ survivorWords ω k := by
      have := wordSubword_mem_survivorWords hw.2 (by omega : k ≤ k + m - 1)
      rwa [wordSubword_wordSubword w (by omega) (by omega)] at this
    obtain ⟨n, hn, hwn⟩ : ∃ n, ∃ h : n + m ≤ k + m, wordSubword w n m h = ω n := by
      by_contra! hall; exact hsurv ((mem_survivorWords_iff ω w).mpr hall)
    have hnk : n = k := by
      by_contra hne; have hnm : n + m ≤ k + m - 1 := by omega
      have hsub := (mem_survivorWords_iff ω _).mp hw.2 n hnm
      rw [wordSubword_wordSubword w (by omega) hnm] at hsub; exact hsub hwn
    subst hnk; rw [lowerHoleWords, Finset.mem_image]
    refine ⟨wordSubword w 0 n (by omega), hpre, funext fun i ↦ ?_⟩
    by_cases hi : i.1 < n
    · simpa using wordAppend_apply_lt (wordSubword w 0 n (by omega)) (ω n) hi
    · rw [wordAppend_apply_ge (wordSubword w 0 n (by omega)) (ω n) (by omega) i.2, ← hwn]
      exact congrArg w (Fin.ext (by simp; omega))

/-- Universal lower recurrence bound for `1 ≤ m`: `b |Σ_{k+m-1}| ≤ |Σ_{k+m}| + |Σ_k|`. -/
theorem le_card_survivorWords_add_lower (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    b * (survivorWords ω (k + m - 1)).card ≤
      (survivorWords ω (k + m)).card + (survivorWords ω k).card := by
  calc b * (survivorWords ω (k + m - 1)).card = (lowerExtWords ω k).card :=
        (card_lowerExtWords hm ω k).symm
    _ ≤ (lowerHoleWords ω k ∪ survivorWords ω (k + m)).card :=
        Finset.card_le_card (lowerExtWords_subset_union hm ω k)
    _ = (survivorWords ω (k + m)).card + (survivorWords ω k).card := by
        rw [Finset.card_union_of_disjoint (disjoint_lowerHoleWords_survivorWords ω k),
          card_lowerHoleWords, Nat.add_comm]

/-- Integer form of the universal lower recurrence: `b |Σ_{k+m-1}| - |Σ_k| ≤ |Σ_{k+m}|`. -/
theorem le_card_survivorWords_add_lower_int (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    (b : ℤ) * (survivorWords ω (k + m - 1)).card - (survivorWords ω k).card ≤
      (survivorWords ω (k + m)).card := by
  have h := le_card_survivorWords_add_lower hm ω k; omega

/-- Sharp lower recurrence equality when `ω` is totally distinct at position `k`. -/
theorem card_survivorWords_add_eq_of_isTotallyDistinctAt (hm : 1 ≤ m)
    {ω : ℕ → Fin m → Fin b} {k : ℕ} (htd : IsTotallyDistinctAt ω k) :
    (survivorWords ω (k + m)).card + (survivorWords ω k).card =
      b * (survivorWords ω (k + m - 1)).card := by
  have hsub : lowerHoleWords ω k ∪ survivorWords ω (k + m) = lowerExtWords ω k := by
    refine Finset.Subset.antisymm ?_ (lowerExtWords_subset_union hm ω k)
    intro w hw; rw [Finset.mem_union] at hw; rw [lowerExtWords, Finset.mem_filter]
    refine ⟨Finset.mem_univ w, ?_⟩
    rcases hw with hw | hw
    · rw [lowerHoleWords, Finset.mem_image] at hw; obtain ⟨c, hc, rfl⟩ := hw
      rw [mem_survivorWords_iff]; intro n hn
      by_cases hnk : n + m ≤ k
      · rw [wordSubword_wordSubword (wordAppend c (ω k)) (by omega) hn,
          wordSubword_wordAppend_left c (ω k) hnk]
        exact (mem_survivorWords_iff ω c).mp hc n hnk
      · obtain ⟨i, hi, hne⟩ := htd (k - n) (by omega) (le_min (by omega) (by omega))
        intro heq; have hv := congr_fun heq ⟨k - n + i, by omega⟩
        simp only [wordSubword_apply] at hv
        have happ := wordAppend_apply_ge c (ω k) (by omega : k ≤ n + (k - n + i)) (by omega)
        simp only [show n + (k - n + i) - k = i by omega] at happ
        rw [show k - (k - n) = n by omega] at hne
        exact hne (happ.symm.trans (by simpa [wordSubword_apply] using hv))
    · exact wordSubword_mem_survivorWords hw (by omega)
  rw [← card_lowerHoleWords ω k, Nat.add_comm,
    ← Finset.card_union_of_disjoint (disjoint_lowerHoleWords_survivorWords ω k), hsub,
    card_lowerExtWords hm ω k]

/-- Integer form of the sharp lower recurrence when `ω` is totally distinct at position `k`. -/
theorem card_survivorWords_add_eq_of_isTotallyDistinctAt_int (hm : 1 ≤ m)
    {ω : ℕ → Fin m → Fin b} {k : ℕ} (htd : IsTotallyDistinctAt ω k) :
    ((survivorWords ω (k + m)).card : ℤ) =
      (b : ℤ) * (survivorWords ω (k + m - 1)).card - (survivorWords ω k).card := by
  have h := card_survivorWords_add_eq_of_isTotallyDistinctAt hm htd; omega

/-- Shifted upper recurrence bound for `(survivorWords ω (k + 1)).card` when `m ≤ k + 1`. -/
theorem card_survivorWords_succ_le_upper {k : ℕ} (hk : m ≤ k + 1)
    (ω : ℕ → Fin m → Fin b) :
    (survivorWords ω (k + 1)).card ≤
      (b - 1) * ∑ j ∈ Finset.range m, (survivorWords ω (k + 1 - m + j)).card := by
  have h := card_survivorWords_add_le_upper ω (k + 1 - m); rwa [Nat.sub_add_cancel hk] at h

/-- Shifted sharp upper recurrence when `ω` is progressively overlapping at `k + 1 - m`. -/
theorem card_survivorWords_succ_eq_of_isProgressivelyOverlappingAt (hm : 1 ≤ m) {k : ℕ}
    (hk : m ≤ k + 1) {ω : ℕ → Fin m → Fin b}
    (hpo : IsProgressivelyOverlappingAt ω (k + 1 - m)) :
    (survivorWords ω (k + 1)).card =
      (b - 1) * ∑ j ∈ Finset.range m, (survivorWords ω (k + 1 - m + j)).card := by
  have h := card_survivorWords_add_eq_of_isProgressivelyOverlappingAt hm hpo
  rwa [Nat.sub_add_cancel hk] at h

/-- Shifted lower recurrence bound for `(survivorWords ω (k + 1)).card` when `m ≤ k + 1`. -/
theorem le_card_survivorWords_succ_lower (hm : 1 ≤ m) {k : ℕ} (hk : m ≤ k + 1)
    (ω : ℕ → Fin m → Fin b) :
    b * (survivorWords ω k).card ≤
      (survivorWords ω (k + 1)).card + (survivorWords ω (k + 1 - m)).card := by
  have h := le_card_survivorWords_add_lower hm ω (k + 1 - m)
  rw [Nat.sub_add_cancel hk, Nat.add_sub_cancel] at h; exact h

/-- Shifted sharp lower recurrence when `ω` is totally distinct at `k + 1 - m`. -/
theorem card_survivorWords_succ_eq_of_isTotallyDistinctAt (hm : 1 ≤ m) {k : ℕ}
    (hk : m ≤ k + 1) {ω : ℕ → Fin m → Fin b} (htd : IsTotallyDistinctAt ω (k + 1 - m)) :
    (survivorWords ω (k + 1)).card + (survivorWords ω (k + 1 - m)).card =
      b * (survivorWords ω k).card := by
  have h := card_survivorWords_add_eq_of_isTotallyDistinctAt hm htd
  rw [Nat.sub_add_cancel hk, Nat.add_sub_cancel] at h; exact h

end OverlapAndDistinct

end MovingHole
