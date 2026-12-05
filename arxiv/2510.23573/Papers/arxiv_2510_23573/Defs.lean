module

/- Source paper attribution (adapted work):
Kyle Celano, Abigail Ollson, Niraj Velankar, and Jun Yan,
"An Erdős–Szekeres type result for words with repeats", arXiv:2510.23573,
https://arxiv.org/abs/2510.23573 (Discrete Mathematics & Theoretical Computer Science,
vol. 28:1, Permutation Patterns 2025, DOI: 10.46298/dmtcs.16801, 2026).
Copyright © 2026 Kyle Celano, Abigail Ollson, Niraj Velankar, and Jun Yan.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
(CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
source paper; no endorsement by the original authors or licensor is implied.
See README.md. -/

public import PaperLib.Combinatorics.ParkingFunction.InversionSequence
public import PaperLib.Combinatorics.Words.WordPattern

import PaperLib.Order.Monotone.ErdosSzekeres

/-!
# Definitions, Pattern Constructors, and Erdős–Szekeres Lemmas (`arXiv:2510.23573`)

Core definitions, pattern constructors, inversion-sequence bridges, and the word Erdős–Szekeres
theorem for Celano, Ollson, Velankar, and Yan, *An Erdős–Szekeres type result for words with
repeats* (`arXiv:2510.23573`, Section 1):

1. **Word orientations (`WordDir` and `orient`)**: `WordDir` ($\{\mathrm{id}, \mathrm{rev}\}$) and
   `orient w e` ($w^e$), preserving length, alphabet, and Cayley permutation status.
2. **Monotonicity predicates and the word Erdős–Szekeres theorem**: `IsNonDecreasing`,
   `IsStrictlyIncreasing`, `IsNonIncreasing`, and `IsStrictlyDecreasing`, together with
   `erdos_szekeres_sublist_of_le`, `erdos_szekeres_sublist`, and duplicate-free strict and
   pattern specializations.
3. **Inversion sequences**: `IsInversionSequence` ($w_i < i$ in $1$-based indexing), explicit
   equivalences `ofInversionSequence`, `toInversionSequence`, and `inversionSequenceSubtypeEquiv`
   to the canonical product-of-chains carrier `Combinatorics.InversionSequence`, and the Section 1
   benchmark `002135`.
4. **Canonical pattern constructors and unavoidable pattern families**: `constPattern` ($0^m$),
   `blockRepeatPattern` ($0^{k+1}1^{k+1}\cdots m^{k+1}$), `doublePattern` ($(0011\cdots nn)^e$),
   `incWord` ($01\cdots n$), and `biMonotonePattern` ($(01\cdots n)^{e_1}(01\cdots n)^{e_2}$),
   their `List.IsCayleyPerm` proofs, and the disjunction predicates
   `ContainsUnavoidableRepeatPattern`, `ContainsAsymmetricRepeatPattern`, and
   `ContainsUniformRepeatPattern`.

## Main declarations

- `Papers.arxiv_2510_23573.WordDir`, `Papers.arxiv_2510_23573.WordDir.flip`,
  `Papers.arxiv_2510_23573.WordDir.applyFin`: word orientation tags and index involutions.
- `Papers.arxiv_2510_23573.IsNonDecreasing`, `Papers.arxiv_2510_23573.IsStrictlyIncreasing`,
  `Papers.arxiv_2510_23573.IsNonIncreasing`, `Papers.arxiv_2510_23573.IsStrictlyDecreasing`,
  `Papers.arxiv_2510_23573.erdos_szekeres_sublist_of_le`,
  `Papers.arxiv_2510_23573.erdos_szekeres_sublist`,
  `Papers.arxiv_2510_23573.erdos_szekeres_strict_of_nodup`,
  `Papers.arxiv_2510_23573.erdos_szekeres_pattern_of_nodup`: monotone word predicates and
  Erdős–Szekeres theorems.
- `Papers.arxiv_2510_23573.IsInversionSequence`,
  `Papers.arxiv_2510_23573.ofInversionSequence`,
  `Papers.arxiv_2510_23573.toInversionSequence`,
  `Papers.arxiv_2510_23573.inversionSequenceSubtypeEquiv`,
  `Papers.arxiv_2510_23573.isInversionSequence_iff_exists_inversionSequence`,
  `Papers.arxiv_2510_23573.invSeq002135`: inversion sequences and canonical carrier bridge.
- `Papers.arxiv_2510_23573.orient`, `Papers.arxiv_2510_23573.isCayleyPerm_orient`,
  `Papers.arxiv_2510_23573.containsPattern_orient_iff`: word orientation.
- `Papers.arxiv_2510_23573.constPattern`, `Papers.arxiv_2510_23573.blockRepeatPattern`,
  `Papers.arxiv_2510_23573.doublePattern`, `Papers.arxiv_2510_23573.incWord`,
  `Papers.arxiv_2510_23573.biMonotonePattern`,
  `Papers.arxiv_2510_23573.ContainsUnavoidableRepeatPattern`,
  `Papers.arxiv_2510_23573.ContainsAsymmetricRepeatPattern`,
  `Papers.arxiv_2510_23573.ContainsUniformRepeatPattern`: canonical pattern families.

## Source correspondence

- `final.tex` (lines 90–188, 476–491):
  - Monotone words and `\label{thm:ES}` (lines 119–129): `IsNonDecreasing`,
    `IsStrictlyIncreasing`, `IsNonIncreasing`, `IsStrictlyDecreasing`, `erdos_szekeres_sublist`,
    `erdos_szekeres_pattern_of_nodup`.
  - Inversion sequences (lines 133–135): `IsInversionSequence`, `ofInversionSequence`,
    `toInversionSequence`, `inversionSequenceSubtypeEquiv`, `invSeq002135`,
    `isInversionSequence_example`.
  - Word orientations and pattern families (lines 162–185, 476–491): `WordDir`, `orient`,
    `constPattern`, `blockRepeatPattern`, `doublePattern`, `incWord`, `biMonotonePattern`,
    `ContainsUnavoidableRepeatPattern`, `ContainsAsymmetricRepeatPattern`,
    `ContainsUniformRepeatPattern`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_23573

open List

/-! ### 1. Word Orientation Tag -/

/-- Orientation tag $e \in \{\mathrm{id}, \mathrm{rev}\}$ indicating either the identity word or its
reversal. -/
inductive WordDir : Type
  | id
  | rev
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance enumerating `.id` and `.rev`. -/
instance instFintypeWordDir : Fintype WordDir where
  elems := {.id, .rev}
  complete e := by cases e <;> simp

namespace WordDir

/-- Reversal toggle swapping `.id` and `.rev`. -/
def flip : WordDir → WordDir
  | .id => .rev
  | .rev => .id

theorem flip_def (e : WordDir) : e.flip = match e with | .id => .rev | .rev => .id := by
  cases e <;> rfl

@[simp, grind =] theorem flip_id : WordDir.id.flip = .rev := rfl
@[simp, grind =] theorem flip_rev : WordDir.rev.flip = .id := rfl
@[simp, grind =] theorem flip_flip (e : WordDir) : e.flip.flip = e := by cases e <;> rfl

/-- Index involution on `Fin m`: identity when `.id` and reversal `Fin.rev` when `.rev`. -/
def applyFin {m : ℕ} (e : WordDir) (i : Fin m) : Fin m :=
  match e with
  | .id => i
  | .rev => i.rev

theorem applyFin_def {m : ℕ} (e : WordDir) (i : Fin m) :
    e.applyFin i = match e with | .id => i | .rev => i.rev := rfl

@[simp, grind =] theorem applyFin_id {m : ℕ} (i : Fin m) : WordDir.id.applyFin i = i := rfl
@[simp, grind =] theorem applyFin_rev {m : ℕ} (i : Fin m) : WordDir.rev.applyFin i = i.rev := rfl
@[simp, grind =] theorem applyFin_applyFin {m : ℕ} (e : WordDir) (i : Fin m) :
    e.applyFin (e.applyFin i) = i := by cases e <;> simp

theorem applyFin_injective {m : ℕ} (e : WordDir) : Function.Injective (e.applyFin (m := m)) := by
  intro i j hij; simpa using congrArg e.applyFin hij

theorem forall_iff {P : WordDir → Prop} : (∀ e : WordDir, P e) ↔ P .id ∧ P .rev :=
  ⟨fun h ↦ ⟨h .id, h .rev⟩, fun ⟨h₁, h₂⟩ e ↦ by cases e <;> assumption⟩

theorem exists_iff {P : WordDir → Prop} : (∃ e : WordDir, P e) ↔ P .id ∨ P .rev :=
  ⟨fun ⟨e, he⟩ ↦ by cases e <;> [exact Or.inl he; exact Or.inr he],
   fun h ↦ h.elim (fun h₁ ↦ ⟨.id, h₁⟩) (fun h₂ ↦ ⟨.rev, h₂⟩)⟩

end WordDir

end Papers.arxiv_2510_23573

end

public section

namespace Papers.arxiv_2510_23573

open List

/-! ### 2. Monotonicity Predicates and the Word Erdős–Szekeres Theorem -/

section Monotonicity

variable {α : Type*}

section Preorder

variable [Preorder α]

/-- A word `w : List α` is non-decreasing if `wᵢ ≤ wⱼ` for all indices `i < j`. -/
def IsNonDecreasing (w : List α) : Prop := w.Pairwise (· ≤ ·)

theorem isNonDecreasing_def (w : List α) : IsNonDecreasing w ↔ w.Pairwise (· ≤ ·) := Iff.rfl

theorem isNonDecreasing_iff_get {w : List α} :
    IsNonDecreasing w ↔ ∀ i j : Fin w.length, i < j → w.get i ≤ w.get j :=
  List.pairwise_iff_get

/-- A word `w : List α` is strictly increasing if `wᵢ < wⱼ` for all indices `i < j`. -/
def IsStrictlyIncreasing (w : List α) : Prop := w.Pairwise (· < ·)

theorem isStrictlyIncreasing_def (w : List α) :
    IsStrictlyIncreasing w ↔ w.Pairwise (· < ·) := Iff.rfl

theorem isStrictlyIncreasing_iff_get {w : List α} :
    IsStrictlyIncreasing w ↔ ∀ i j : Fin w.length, i < j → w.get i < w.get j :=
  List.pairwise_iff_get

/-- A word `w : List α` is non-increasing if `wⱼ ≤ wᵢ` for all indices `i < j`. -/
def IsNonIncreasing (w : List α) : Prop := w.Pairwise (· ≥ ·)

theorem isNonIncreasing_def (w : List α) : IsNonIncreasing w ↔ w.Pairwise (· ≥ ·) := Iff.rfl

theorem isNonIncreasing_iff_get {w : List α} :
    IsNonIncreasing w ↔ ∀ i j : Fin w.length, i < j → w.get j ≤ w.get i :=
  List.pairwise_iff_get

/-- A word `w : List α` is strictly decreasing if `wⱼ < wᵢ` for all indices `i < j`. -/
def IsStrictlyDecreasing (w : List α) : Prop := w.Pairwise (· > ·)

theorem isStrictlyDecreasing_def (w : List α) :
    IsStrictlyDecreasing w ↔ w.Pairwise (· > ·) := Iff.rfl

theorem isStrictlyDecreasing_iff_get {w : List α} :
    IsStrictlyDecreasing w ↔ ∀ i j : Fin w.length, i < j → w.get j < w.get i :=
  List.pairwise_iff_get

@[simp] theorem isNonDecreasing_nil : IsNonDecreasing ([] : List α) := Pairwise.nil
@[simp] theorem isStrictlyIncreasing_nil : IsStrictlyIncreasing ([] : List α) := Pairwise.nil
@[simp] theorem isNonIncreasing_nil : IsNonIncreasing ([] : List α) := Pairwise.nil
@[simp] theorem isStrictlyDecreasing_nil : IsStrictlyDecreasing ([] : List α) := Pairwise.nil
@[simp] theorem isNonDecreasing_singleton (a : α) : IsNonDecreasing ([a] : List α) :=
  pairwise_singleton _ a
@[simp] theorem isStrictlyIncreasing_singleton (a : α) : IsStrictlyIncreasing ([a] : List α) :=
  pairwise_singleton _ a
@[simp] theorem isNonIncreasing_singleton (a : α) : IsNonIncreasing ([a] : List α) :=
  pairwise_singleton _ a
@[simp] theorem isStrictlyDecreasing_singleton (a : α) : IsStrictlyDecreasing ([a] : List α) :=
  pairwise_singleton _ a

theorem isNonDecreasing_sublist {u w : List α} (huw : u <+ w) (hw : IsNonDecreasing w) :
    IsNonDecreasing u := Pairwise.sublist huw hw
theorem isStrictlyIncreasing_sublist {u w : List α} (huw : u <+ w)
    (hw : IsStrictlyIncreasing w) : IsStrictlyIncreasing u := Pairwise.sublist huw hw
theorem isNonIncreasing_sublist {u w : List α} (huw : u <+ w) (hw : IsNonIncreasing w) :
    IsNonIncreasing u := Pairwise.sublist huw hw
theorem isStrictlyDecreasing_sublist {u w : List α} (huw : u <+ w)
    (hw : IsStrictlyDecreasing w) : IsStrictlyDecreasing u := Pairwise.sublist huw hw

theorem isStrictlyIncreasing_imp_isNonDecreasing {w : List α} (hw : IsStrictlyIncreasing w) :
    IsNonDecreasing w := hw.imp fun h ↦ h.le
theorem isStrictlyDecreasing_imp_isNonIncreasing {w : List α} (hw : IsStrictlyDecreasing w) :
    IsNonIncreasing w := hw.imp fun h ↦ h.le
theorem nodup_of_isStrictlyIncreasing {w : List α} (hw : IsStrictlyIncreasing w) : w.Nodup :=
  hw.imp fun h ↦ h.ne
theorem nodup_of_isStrictlyDecreasing {w : List α} (hw : IsStrictlyDecreasing w) : w.Nodup :=
  hw.imp fun h ↦ h.ne'

@[simp, grind =] theorem isNonDecreasing_reverse_iff {w : List α} :
    IsNonDecreasing w.reverse ↔ IsNonIncreasing w := List.pairwise_reverse
@[simp, grind =] theorem isNonIncreasing_reverse_iff {w : List α} :
    IsNonIncreasing w.reverse ↔ IsNonDecreasing w := List.pairwise_reverse
@[simp, grind =] theorem isStrictlyIncreasing_reverse_iff {w : List α} :
    IsStrictlyIncreasing w.reverse ↔ IsStrictlyDecreasing w := List.pairwise_reverse
@[simp, grind =] theorem isStrictlyDecreasing_reverse_iff {w : List α} :
    IsStrictlyDecreasing w.reverse ↔ IsStrictlyIncreasing w := List.pairwise_reverse

end Preorder

section PartialOrder

variable [PartialOrder α]

/-- A duplicate-free non-decreasing word is strictly increasing. -/
theorem isStrictlyIncreasing_of_isNonDecreasing_nodup {w : List α}
    (hw : IsNonDecreasing w) (hnodup : w.Nodup) : IsStrictlyIncreasing w :=
  (hw.and hnodup).imp fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne

/-- A duplicate-free non-increasing word is strictly decreasing. -/
theorem isStrictlyDecreasing_of_isNonIncreasing_nodup {w : List α}
    (hw : IsNonIncreasing w) (hnodup : w.Nodup) : IsStrictlyDecreasing w :=
  (hw.and hnodup).imp fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne.symm

end PartialOrder

section Benchmarks

/-- Benchmark: `00122` is non-decreasing. -/
theorem isNonDecreasing_example : IsNonDecreasing ([0, 0, 1, 2, 2] : List ℕ) := by
  rw [isNonDecreasing_def]; decide

/-- Benchmark: `0123` is strictly increasing. -/
theorem isStrictlyIncreasing_example : IsStrictlyIncreasing ([0, 1, 2, 3] : List ℕ) := by
  rw [isStrictlyIncreasing_def]; decide

/-- Negative benchmark: `021` is not non-decreasing. -/
theorem not_isNonDecreasing_example : ¬ IsNonDecreasing ([0, 2, 1] : List ℕ) := by
  rw [isNonDecreasing_def]; decide

end Benchmarks

private lemma exists_sublist_pairwise_of_orderEmbedding {w : List α} {m : ℕ}
    {R : α → α → Prop} (e : Fin m ↪o Fin w.length)
    (hR : ∀ i j : Fin m, i < j → R (w.get (e i)) (w.get (e j))) :
    ∃ u : List α, u <+ w ∧ u.length = m ∧ u.Pairwise R := by
  let S : Finset (Fin w.length) := Finset.univ.map e.toEmbedding
  have hcard : S.card = m := by simp [S]
  have hord : S.orderEmbOfFin rfl = (Fin.castOrderIso hcard).toOrderEmbedding.trans e := by
    symm
    refine Finset.orderEmbOfFin_unique' rfl fun k ↦ Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
  refine ⟨w.extractSubword S, w.extractSubword_sublist S,
    (w.length_extractSubword S).trans hcard, pairwise_iff_get.mpr fun i j hij ↦ ?_⟩
  rw [get_extractSubword, get_extractSubword, hord]
  exact hR _ _ hij

section ErdosSzekeres

variable [LinearOrder α]

/-- **Erdős–Szekeres theorem for words** (inequality form): every word `w` of length at least
`r * s + 1` contains a non-decreasing subword of length `r + 1` or a non-increasing subword of
length `s + 1`. -/
theorem erdos_szekeres_sublist_of_le (r s : ℕ) (w : List α) (hw : r * s + 1 ≤ w.length) :
    (∃ u : List α, u <+ w ∧ u.length = r + 1 ∧ IsNonDecreasing u) ∨
      (∃ u : List α, u <+ w ∧ u.length = s + 1 ∧ IsNonIncreasing u) := by
  rcases exists_monotone_or_antitone_succ_of_le hw w.get with ⟨g, hg⟩ | ⟨h, hh⟩
  · exact Or.inl (exists_sublist_pairwise_of_orderEmbedding g fun _ _ hij ↦ hg hij.le)
  · exact Or.inr (exists_sublist_pairwise_of_orderEmbedding h fun _ _ hij ↦ hh hij.le)

/-- **Erdős–Szekeres theorem for words**: every word `w` of length `r * s + 1` contains a
non-decreasing subword of length `r + 1` or a non-increasing subword of length `s + 1`. -/
theorem erdos_szekeres_sublist (r s : ℕ) (w : List α) (hw : w.length = r * s + 1) :
    (∃ u : List α, u <+ w ∧ u.length = r + 1 ∧ IsNonDecreasing u) ∨
      (∃ u : List α, u <+ w ∧ u.length = s + 1 ∧ IsNonIncreasing u) :=
  erdos_szekeres_sublist_of_le r s w hw.ge

/-- **Erdős–Szekeres theorem for duplicate-free words**: every `Nodup` word of length at least
`r * s + 1` contains a strictly increasing subword of length `r + 1` or a strictly decreasing
subword of length `s + 1`. -/
theorem erdos_szekeres_strict_of_nodup (r s : ℕ) {w : List α} (hnodup : w.Nodup)
    (hw : r * s + 1 ≤ w.length) :
    (∃ u : List α, u <+ w ∧ u.length = r + 1 ∧ IsStrictlyIncreasing u) ∨
      (∃ u : List α, u <+ w ∧ u.length = s + 1 ∧ IsStrictlyDecreasing u) := by
  rcases erdos_szekeres_sublist_of_le r s w hw with ⟨u, hu, hlen, hnd⟩ | ⟨u, hu, hlen, hni⟩
  · exact Or.inl ⟨u, hu, hlen,
      isStrictlyIncreasing_of_isNonDecreasing_nodup hnd (hnodup.sublist hu)⟩
  · exact Or.inr ⟨u, hu, hlen,
      isStrictlyDecreasing_of_isNonIncreasing_nodup hni (hnodup.sublist hu)⟩

/-- `w` contains the strictly increasing pattern `List.range m` iff `w` has a strictly increasing
subword of length `m`. -/
theorem containsPattern_range_iff_exists_sublist {w : List α} {m : ℕ} :
    w.ContainsPattern (List.range m) ↔
      ∃ u : List α, u <+ w ∧ u.length = m ∧ IsStrictlyIncreasing u := by
  rw [containsPattern_range_iff]
  constructor
  · rintro ⟨e, hsm⟩
    exact exists_sublist_pairwise_of_orderEmbedding e fun _ _ hij ↦ hsm hij
  · rintro ⟨u, huw, hlen, hinc⟩
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp huw
    refine ⟨(Fin.castOrderIso hlen.symm).toOrderEmbedding.trans f, fun i j hij ↦ ?_⟩
    change w.get (f (i.cast hlen.symm)) < w.get (f (j.cast hlen.symm))
    rw [← hf, ← hf]
    exact isStrictlyIncreasing_iff_get.mp hinc _ _ hij

/-- `w` contains the strictly decreasing pattern `(List.range m).reverse` iff `w` has a strictly
decreasing subword of length `m`. -/
theorem containsPattern_range_reverse_iff_exists_sublist {w : List α} {m : ℕ} :
    w.ContainsPattern (List.range m).reverse ↔
      ∃ u : List α, u <+ w ∧ u.length = m ∧ IsStrictlyDecreasing u := by
  rw [containsPattern_range_reverse_iff]
  constructor
  · rintro ⟨e, hsa⟩
    exact exists_sublist_pairwise_of_orderEmbedding e fun _ _ hij ↦ hsa hij
  · rintro ⟨u, huw, hlen, hdec⟩
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp huw
    refine ⟨(Fin.castOrderIso hlen.symm).toOrderEmbedding.trans f, fun i j hij ↦ ?_⟩
    change w.get (f (j.cast hlen.symm)) < w.get (f (i.cast hlen.symm))
    rw [← hf, ← hf]
    exact isStrictlyDecreasing_iff_get.mp hdec _ _ hij

/-- **Permutation specialization of Erdős–Szekeres**: every duplicate-free word of length at least
`n ^ 2 + 1` contains either `01⋯n` or `n⋯10`. -/
theorem erdos_szekeres_pattern_of_nodup (n : ℕ) {w : List α} (hnodup : w.Nodup)
    (hw : n ^ 2 + 1 ≤ w.length) :
    w.ContainsPattern (List.range (n + 1)) ∨ w.ContainsPattern (List.range (n + 1)).reverse := by
  rw [sq] at hw
  rcases erdos_szekeres_strict_of_nodup n n hnodup hw with h | h
  · exact Or.inl (containsPattern_range_iff_exists_sublist.mpr h)
  · exact Or.inr (containsPattern_range_reverse_iff_exists_sublist.mpr h)

end ErdosSzekeres

end Monotonicity

/-! ### 3. Inversion Sequences and Canonical Carrier Bridge -/

section InversionSequence

/-- An inversion sequence is a word `w : List ℕ` satisfying `wᵢ < i` in 1-based indexing
(`w.get i < i.val + 1` for every `i : Fin w.length`). -/
def IsInversionSequence (w : List ℕ) : Prop :=
  ∀ i : Fin w.length, w.get i < i.val + 1

theorem isInversionSequence_def (w : List ℕ) :
    IsInversionSequence w ↔ ∀ i : Fin w.length, w.get i < i.val + 1 := by rfl

/-- Zero-based indexing characterization of inversion sequences: `w[k] ≤ k` for all
`k < w.length`. -/
theorem isInversionSequence_iff_getElem_le {w : List ℕ} :
    IsInversionSequence w ↔ ∀ (k : ℕ) (hk : k < w.length), w[k] ≤ k := by
  simp only [isInversionSequence_def, get_eq_getElem]
  exact ⟨fun h k hk ↦ Nat.lt_succ_iff.mp (h ⟨k, hk⟩),
    fun h i ↦ Nat.lt_succ_iff.mpr (h i.val i.isLt)⟩

@[simp]
theorem isInversionSequence_nil : IsInversionSequence ([] : List ℕ) := by
  rw [isInversionSequence_def]; exact fun i ↦ Fin.elim0 i

/-- Convert a canonical `Combinatorics.InversionSequence n` element into a word `List ℕ`. -/
def ofInversionSequence {n : ℕ} (ρ : Combinatorics.InversionSequence n) : List ℕ :=
  List.ofFn fun i ↦ (ρ i : ℕ)

theorem ofInversionSequence_def {n : ℕ} (ρ : Combinatorics.InversionSequence n) :
    ofInversionSequence ρ = List.ofFn fun i ↦ (ρ i : ℕ) := by rfl

@[simp, grind =]
theorem length_ofInversionSequence {n : ℕ} (ρ : Combinatorics.InversionSequence n) :
    (ofInversionSequence ρ).length = n := by
  simp [ofInversionSequence]

@[simp, grind =]
theorem getElem_ofInversionSequence {n : ℕ} (ρ : Combinatorics.InversionSequence n)
    (k : ℕ) (hk : k < (ofInversionSequence ρ).length) :
    (ofInversionSequence ρ)[k] = (ρ ⟨k, length_ofInversionSequence ρ ▸ hk⟩ : ℕ) := by
  simp [ofInversionSequence]

/-- Convert a word `w : List ℕ` satisfying `IsInversionSequence w` into a canonical
`Combinatorics.InversionSequence w.length`. -/
def toInversionSequence (w : List ℕ) (hw : IsInversionSequence w) :
    Combinatorics.InversionSequence w.length :=
  fun i ↦ ⟨w.get i, (isInversionSequence_def w).mp hw i⟩

theorem toInversionSequence_def (w : List ℕ) (hw : IsInversionSequence w) :
    toInversionSequence w hw = fun i ↦ ⟨w.get i, (isInversionSequence_def w).mp hw i⟩ := by rfl

@[simp, grind =]
theorem val_toInversionSequence (w : List ℕ) (hw : IsInversionSequence w) (i : Fin w.length) :
    (toInversionSequence w hw i : ℕ) = w.get i := by rfl

/-- Every word coming from `Combinatorics.InversionSequence n` satisfies `IsInversionSequence`. -/
theorem isInversionSequence_ofInversionSequence {n : ℕ} (ρ : Combinatorics.InversionSequence n) :
    IsInversionSequence (ofInversionSequence ρ) := by
  rw [isInversionSequence_iff_getElem_le]
  intro k hk
  rw [getElem_ofInversionSequence]
  exact Combinatorics.InversionSequence.val_le_coe ρ ⟨k, length_ofInversionSequence ρ ▸ hk⟩

/-- Round-trip: `ofInversionSequence` after `toInversionSequence` recovers `w`. -/
theorem ofInversionSequence_toInversionSequence {w : List ℕ} (hw : IsInversionSequence w) :
    ofInversionSequence (toInversionSequence w hw) = w := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  rw [getElem_ofInversionSequence, val_toInversionSequence, get_eq_getElem]

/-- Length-`n` words satisfying `IsInversionSequence` are in canonical bijection with
`Combinatorics.InversionSequence n`. -/
def inversionSequenceSubtypeEquiv (n : ℕ) :
    { w : List ℕ // w.length = n ∧ IsInversionSequence w } ≃
      Combinatorics.InversionSequence n where
  toFun w := fun i ↦ ⟨w.1.get (i.cast w.2.1.symm), (isInversionSequence_def w.1).mp w.2.2 _⟩
  invFun ρ := ⟨ofInversionSequence ρ, length_ofInversionSequence ρ,
    isInversionSequence_ofInversionSequence ρ⟩
  left_inv w := by
    ext1
    refine List.ext_getElem (by simp [w.2.1]) fun k hk₁ hk₂ ↦ ?_
    simp [get_eq_getElem]
  right_inv ρ := by
    ext i
    simp [get_eq_getElem]

/-- Characterization of `IsInversionSequence w` as membership in the image of
`Combinatorics.InversionSequence w.length`. -/
theorem isInversionSequence_iff_exists_inversionSequence {w : List ℕ} :
    IsInversionSequence w ↔
      ∃ ρ : Combinatorics.InversionSequence w.length, w = ofInversionSequence ρ := by
  refine ⟨fun hw ↦ ⟨toInversionSequence w hw, (ofInversionSequence_toInversionSequence hw).symm⟩,
    ?_⟩
  rintro ⟨ρ, h⟩
  rw [h]
  exact isInversionSequence_ofInversionSequence ρ

/-- Benchmark: `002135` is an inversion sequence. -/
theorem isInversionSequence_example : IsInversionSequence [0, 0, 2, 1, 3, 5] := by
  rw [isInversionSequence_def]; decide

/-- Canonical `Combinatorics.InversionSequence 6` witness for the Section 1 example `002135`. -/
def invSeq002135 : Combinatorics.InversionSequence 6 :=
  toInversionSequence [0, 0, 2, 1, 3, 5] isInversionSequence_example

theorem ofInversionSequence_invSeq002135 :
    ofInversionSequence invSeq002135 = [0, 0, 2, 1, 3, 5] := by
  rw [invSeq002135]; exact ofInversionSequence_toInversionSequence isInversionSequence_example

/-- Negative benchmark: `021` is not an inversion sequence since `2 > 1` at 0-based index `1`. -/
theorem not_isInversionSequence_example : ¬ IsInversionSequence [0, 2, 1] := by
  rw [isInversionSequence_def]; decide

end InversionSequence

/-! ### 4. Word Orientations -/

section Orientation

variable {α β : Type*}

/-- Orient a finite word `w : List α` according to `e : WordDir`, returning `w` when `e = .id`
and `w.reverse` when `e = .rev`. -/
def orient (w : List α) (e : WordDir) : List α :=
  match e with
  | .id => w
  | .rev => w.reverse

theorem orient_def (w : List α) (e : WordDir) :
    orient w e = match e with | .id => w | .rev => w.reverse := by rfl

@[simp, grind =] theorem orient_id (w : List α) : orient w .id = w := by rfl
@[simp, grind =] theorem orient_rev (w : List α) : orient w .rev = w.reverse := by rfl
@[simp, grind =] theorem orient_nil (e : WordDir) : orient ([] : List α) e = [] := by
  cases e <;> simp [orient_def]
@[simp, grind =] theorem length_orient (w : List α) (e : WordDir) :
    (orient w e).length = w.length := by cases e <;> simp
@[simp, grind =] theorem mem_orient {w : List α} {e : WordDir} {x : α} :
    x ∈ orient w e ↔ x ∈ w := by cases e <;> simp
@[simp, grind =] theorem toFinset_orient [DecidableEq α] (w : List α) (e : WordDir) :
    (orient w e).toFinset = w.toFinset := by cases e <;> simp
@[simp, grind =] theorem count_orient [DecidableEq α] (w : List α) (e : WordDir) (x : α) :
    (orient w e).count x = w.count x := by cases e <;> simp
@[simp, grind =] theorem orient_orient (w : List α) (e : WordDir) :
    orient (orient w e) e = w := by cases e <;> simp
@[simp, grind =] theorem reverse_orient (w : List α) (e : WordDir) :
    (orient w e).reverse = orient w e.flip := by cases e <;> simp

theorem orient_map (f : α → β) (w : List α) (e : WordDir) :
    orient (w.map f) e = (orient w e).map f := by cases e <;> simp

theorem sublist_orient {u w : List α} (h : u <+ w) (e : WordDir) :
    orient u e <+ orient w e := by cases e <;> [exact h; exact h.reverse]

/-- Orientation preserves Cayley permutation status. -/
theorem isCayleyPerm_orient {π : List ℕ} (hπ : π.IsCayleyPerm) (e : WordDir) :
    (orient π e).IsCayleyPerm := by
  cases e with
  | id => exact hπ
  | rev =>
    rw [orient_rev, isCayleyPerm_def, cayleyStandardize_reverse, (isCayleyPerm_def π).mp hπ]

/-- Orienting both host word and pattern by the same `e : WordDir` preserves containment. -/
theorem containsPattern_orient_iff [LinearOrder α] [LinearOrder β]
    {w : List α} {π : List β} (e : WordDir) :
    (orient w e).ContainsPattern (orient π e) ↔ w.ContainsPattern π := by
  cases e with
  | id => rfl
  | rev => exact containsPattern_reverse_iff

/-- Every word contains itself as a pattern. -/
theorem containsPattern_self [LinearOrder α] (w : List α) : w.ContainsPattern w :=
  containsPattern_iff_exists_sublist_isWordOrderIso.mpr ⟨w, Sublist.refl w, IsWordOrderIso.refl w⟩

/-- Pattern containment is downward-closed under sublists of the pattern. -/
theorem containsPattern_of_sublist_right [LinearOrder α] [LinearOrder β]
    {w : List α} {u π : List β} (h : w.ContainsPattern π) (huπ : u <+ π) :
    w.ContainsPattern u :=
  h.trans ((containsPattern_self u).of_sublist huπ)

/-- Benchmark: `(2341)^{rev} = 1432`. -/
theorem orient_benchmark : orient ([2, 3, 4, 1] : List ℕ) .rev = [1, 4, 3, 2] := by rfl

end Orientation

end Papers.arxiv_2510_23573

end
