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

public import Papers.arxiv_2510_23573.Defs

/-!
# Canonical Repeat Pattern Constructors and Pattern Families (`arXiv:2510.23573`)

Pattern constructors and unavoidable pattern disjunctions for Celano, Ollson, Velankar, and Yan,
*An Erdős–Szekeres type result for words with repeats* (`arXiv:2510.23573`, Sections 1 and 4):

1. **Constant and block-repeat patterns**: `constPattern` ($0^m$) and `blockRepeatPattern`
   ($0^{k+1}1^{k+1}\cdots m^{k+1}$), together with length, membership, multiplicity, indexing,
   monotonicity, sublist, and `List.IsCayleyPerm` APIs.
2. **Double monotone and bimonotone patterns**: `doublePattern` ($(0011\cdots nn)^e$), `incWord`
   ($01\cdots n$), and `biMonotonePattern` ($(01\cdots n)^{e_1}(01\cdots n)^{e_2}$).
3. **Unavoidable pattern families**: `ContainsUnavoidableRepeatPattern`,
   `ContainsAsymmetricRepeatPattern`, and `ContainsUniformRepeatPattern`, with diagonal and `k = 1`
   equivalences and Section 1 concrete benchmarks.

## Main declarations

- `Papers.arxiv_2510_23573.constPattern`, `Papers.arxiv_2510_23573.blockRepeatPattern`,
  `Papers.arxiv_2510_23573.doublePattern`, `Papers.arxiv_2510_23573.incWord`,
  `Papers.arxiv_2510_23573.biMonotonePattern`
- `Papers.arxiv_2510_23573.ContainsUnavoidableRepeatPattern`,
  `Papers.arxiv_2510_23573.ContainsAsymmetricRepeatPattern`,
  `Papers.arxiv_2510_23573.ContainsUniformRepeatPattern`
- `Papers.arxiv_2510_23573.containsAsymmetricRepeatPattern_diag_iff`,
  `Papers.arxiv_2510_23573.containsUniformRepeatPattern_one_iff`,
  `Papers.arxiv_2510_23573.containsUnavoidableRepeatPattern_of_uniform`

## Source correspondence

- `final.tex` (lines 113–116, 164–185, 476–491):
  pattern containment benchmark `13043134`, pattern constructors, and pattern families in
  Theorem `\label{prop: word with m repeats}`, Proposition `\label{prop: bound is tight}`,
  Theorem `\label{thm:asym}`, and the uniform `(k + 1)`-occurrence proposition.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_23573

open List

section Patterns

/-- Constant pattern `0^m` of length `m`. -/
def constPattern (m : ℕ) : List ℕ := List.replicate m 0

theorem constPattern_def (m : ℕ) : constPattern m = List.replicate m 0 := by rfl

@[simp, grind =] theorem length_constPattern (m : ℕ) : (constPattern m).length = m :=
  List.length_replicate
@[simp, grind =] theorem constPattern_zero : constPattern 0 = [] := by rfl
@[simp, grind =] theorem mem_constPattern {m x : ℕ} : x ∈ constPattern m ↔ m ≠ 0 ∧ x = 0 :=
  List.mem_replicate

theorem constPattern_sublist_of_le {m n : ℕ} (h : m ≤ n) : constPattern m <+ constPattern n := by
  rw [constPattern_def, constPattern_def]
  exact List.replicate_sublist_replicate 0 |>.mpr h

/-- Every constant pattern `0^m` is a Cayley permutation. -/
theorem isCayleyPerm_constPattern (m : ℕ) : (constPattern m).IsCayleyPerm := by
  rw [isCayleyPerm_def, constPattern_def, cayleyStandardize_replicate]

/-- Containment of `0^m` reduces to a letter of multiplicity at least `m` (when `m > 0`). -/
theorem containsPattern_constPattern_iff {α : Type*} [LinearOrder α] {w : List α} {m : ℕ} :
    w.ContainsPattern (constPattern m) ↔ m = 0 ∨ ∃ x ∈ w, m ≤ w.count x := by
  rw [constPattern_def]
  exact containsPattern_replicate_iff

/-- A word contains `0^(m + 1)` iff some letter occurs at least `m + 1` times. -/
theorem containsPattern_constPattern_succ_iff {α : Type*} [LinearOrder α] {w : List α} {m : ℕ} :
    w.ContainsPattern (constPattern (m + 1)) ↔ ∃ x ∈ w, m + 1 ≤ w.count x := by
  simp [containsPattern_constPattern_iff]

/-- Uniform block-repeat pattern $0^{k+1}1^{k+1}\cdots m^{k+1}$ of length $(m + 1)(k + 1)$. -/
def blockRepeatPattern (k m : ℕ) : List ℕ :=
  (List.range (m + 1)).flatMap (fun i ↦ List.replicate (k + 1) i)

theorem blockRepeatPattern_def (k m : ℕ) :
    blockRepeatPattern k m = (List.range (m + 1)).flatMap (fun i ↦ List.replicate (k + 1) i) := by
  rfl

@[simp, grind =]
theorem blockRepeatPattern_zero (k : ℕ) : blockRepeatPattern k 0 = List.replicate (k + 1) 0 := by
  simp [blockRepeatPattern]

theorem blockRepeatPattern_succ (k m : ℕ) :
    blockRepeatPattern k (m + 1) = blockRepeatPattern k m ++ List.replicate (k + 1) (m + 1) := by
  simp [blockRepeatPattern, List.range_succ, List.flatMap_append]

@[simp, grind =]
theorem length_blockRepeatPattern (k m : ℕ) :
    (blockRepeatPattern k m).length = (m + 1) * (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [blockRepeatPattern_succ, length_append, ih, length_replicate]
    simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]

@[simp, grind =]
theorem mem_blockRepeatPattern {k m x : ℕ} : x ∈ blockRepeatPattern k m ↔ x ≤ m := by
  simp [blockRepeatPattern_def]

@[simp, grind =]
theorem toFinset_blockRepeatPattern (k m : ℕ) :
    (blockRepeatPattern k m).toFinset = Finset.range (m + 1) := by
  ext x; simp

@[simp, grind =]
theorem count_blockRepeatPattern (k m x : ℕ) :
    (blockRepeatPattern k m).count x = if x ≤ m then k + 1 else 0 := by
  induction m with
  | zero =>
    rw [blockRepeatPattern_zero, count_replicate]
    simp only [beq_iff_eq]
    split_ifs <;> omega
  | succ m ih =>
    rw [blockRepeatPattern_succ, count_append, ih, count_replicate]
    simp only [beq_iff_eq]
    split_ifs <;> omega

theorem getElem_blockRepeatPattern (k m i : ℕ) (hi : i < (blockRepeatPattern k m).length) :
    (blockRepeatPattern k m)[i] = i / (k + 1) := by
  induction m generalizing i with
  | zero =>
    have hi0 : i < k + 1 := by simpa using hi
    simp [Nat.div_eq_of_lt hi0]
  | succ m ih =>
    by_cases h : i < (blockRepeatPattern k m).length
    · have happ : (blockRepeatPattern k (m + 1))[i] = (blockRepeatPattern k m)[i] := by
        simpa [blockRepeatPattern_succ] using
          List.getElem_append_left h (bs := List.replicate (k + 1) (m + 1))
      rw [happ, ih i h]
    · have hge : (blockRepeatPattern k m).length ≤ i := Nat.le_of_not_lt h
      have hge' : (m + 1) * (k + 1) ≤ i := by simpa [length_blockRepeatPattern] using hge
      have hi' : i < (m + 1) * (k + 1) + (k + 1) := by
        rw [length_blockRepeatPattern, Nat.add_mul, Nat.one_mul] at hi; exact hi
      have hlt_rep : i - (blockRepeatPattern k m).length <
          (List.replicate (k + 1) (m + 1)).length := by
        rw [length_replicate, length_blockRepeatPattern]; omega
      have happ : (blockRepeatPattern k (m + 1))[i] =
          (List.replicate (k + 1) (m + 1))[i - (blockRepeatPattern k m).length]'hlt_rep := by
        simpa [blockRepeatPattern_succ] using
          List.getElem_append_right hge (bs := List.replicate (k + 1) (m + 1))
      rw [happ, getElem_replicate]
      have hlo : m + 1 ≤ i / (k + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr hge'
      have hhi : i / (k + 1) < m + 2 :=
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr (by simpa [length_blockRepeatPattern] using hi)
      omega

theorem getElem_blockRepeatPattern_reverse (k m i : ℕ)
    (hi : i < (blockRepeatPattern k m).reverse.length) :
    (blockRepeatPattern k m).reverse[i] = m - i / (k + 1) := by
  have hi' : i < (blockRepeatPattern k m).length := by simpa using hi
  rw [List.getElem_reverse hi, getElem_blockRepeatPattern]
  have hi_mul : i < (m + 1) * (k + 1) := by simpa [length_blockRepeatPattern] using hi'
  have hq : i / (k + 1) ≤ m :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr hi_mul)
  have hdiv : i = (k + 1) * (i / (k + 1)) + i % (k + 1) := (Nat.div_add_mod i (k + 1)).symm
  have hmod : i % (k + 1) < k + 1 := Nat.mod_lt i (Nat.succ_pos k)
  have hsub : (blockRepeatPattern k m).length - 1 - i =
      (k + 1) * (m - i / (k + 1)) + (k - i % (k + 1)) := by
    rw [length_blockRepeatPattern, Nat.mul_comm, Nat.mul_add, Nat.mul_one,
      Nat.mul_sub_left_distrib]
    have hmul_le : (k + 1) * (i / (k + 1)) ≤ (k + 1) * m := Nat.mul_le_mul_left _ hq
    omega
  rw [hsub, Nat.mul_add_div (Nat.succ_pos k),
    Nat.div_eq_of_lt (show k - i % (k + 1) < k.succ by omega), Nat.add_zero]

theorem isNonDecreasing_blockRepeatPattern (k m : ℕ) :
    IsNonDecreasing (blockRepeatPattern k m) := by
  rw [isNonDecreasing_iff_get]
  intro i j hij
  simp only [get_eq_getElem, getElem_blockRepeatPattern]
  exact Nat.div_le_div_right hij.le

theorem isNonIncreasing_blockRepeatPattern_reverse (k m : ℕ) :
    IsNonIncreasing (blockRepeatPattern k m).reverse :=
  isNonIncreasing_reverse_iff.mpr (isNonDecreasing_blockRepeatPattern k m)

theorem blockRepeatPattern_sublist_of_le (k : ℕ) {m n : ℕ} (h : m ≤ n) :
    blockRepeatPattern k m <+ blockRepeatPattern k n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact Sublist.refl _
  | succ d ih =>
    rw [← Nat.add_assoc, blockRepeatPattern_succ]
    exact ih.trans (List.sublist_append_left _ _)

theorem blockRepeatPattern_sublist_of_le_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (m : ℕ) :
    blockRepeatPattern k₁ m <+ blockRepeatPattern k₂ m := by
  induction m with
  | zero =>
    rw [blockRepeatPattern_zero, blockRepeatPattern_zero]
    exact List.replicate_sublist_replicate 0 |>.mpr (Nat.add_le_add_right hk 1)
  | succ m ih =>
    rw [blockRepeatPattern_succ, blockRepeatPattern_succ]
    exact ih.append (List.replicate_sublist_replicate (m + 1) |>.mpr (Nat.add_le_add_right hk 1))

/-- Every uniform block-repeat pattern $0^{k+1}1^{k+1}\cdots m^{k+1}$ is a Cayley permutation. -/
theorem isCayleyPerm_blockRepeatPattern (k m : ℕ) : (blockRepeatPattern k m).IsCayleyPerm := by
  rw [isCayleyPerm_iff_toFinset_eq_range, toFinset_blockRepeatPattern, Finset.card_range]

/-- Every oriented uniform block-repeat pattern $(0^{k+1}1^{k+1}\cdots m^{k+1})^e$ is a Cayley
permutation. -/
theorem isCayleyPerm_blockRepeatPattern_orient (k m : ℕ) (e : WordDir) :
    (orient (blockRepeatPattern k m) e).IsCayleyPerm :=
  isCayleyPerm_orient (isCayleyPerm_blockRepeatPattern k m) e

/-- Double monotone pattern $(0011\cdots nn)^e$ of length $2n + 2$. -/
def doublePattern (n : ℕ) (e : WordDir) : List ℕ :=
  orient (blockRepeatPattern 1 n) e

theorem doublePattern_def (n : ℕ) (e : WordDir) :
    doublePattern n e = orient (blockRepeatPattern 1 n) e := by rfl

@[simp, grind =]
theorem doublePattern_id (n : ℕ) : doublePattern n .id = blockRepeatPattern 1 n := by
  rw [doublePattern_def, orient_id]
@[simp, grind =] theorem doublePattern_rev (n : ℕ) :
    doublePattern n .rev = (blockRepeatPattern 1 n).reverse := by
  rw [doublePattern_def, orient_rev]
@[simp, grind =] theorem length_doublePattern (n : ℕ) (e : WordDir) :
    (doublePattern n e).length = 2 * n + 2 := by
  rw [doublePattern_def, length_orient, length_blockRepeatPattern]; omega
@[simp, grind =] theorem mem_doublePattern {n x : ℕ} {e : WordDir} :
    x ∈ doublePattern n e ↔ x ≤ n := by rw [doublePattern_def, mem_orient, mem_blockRepeatPattern]
@[simp, grind =] theorem toFinset_doublePattern (n : ℕ) (e : WordDir) :
    (doublePattern n e).toFinset = Finset.range (n + 1) := by
  rw [doublePattern_def, toFinset_orient, toFinset_blockRepeatPattern]
@[simp, grind =] theorem count_doublePattern (n : ℕ) (e : WordDir) (x : ℕ) :
    (doublePattern n e).count x = if x ≤ n then 2 else 0 := by
  rw [doublePattern_def, count_orient, count_blockRepeatPattern]
@[simp, grind =] theorem reverse_doublePattern (n : ℕ) (e : WordDir) :
    (doublePattern n e).reverse = doublePattern n e.flip := by
  rw [doublePattern_def, reverse_orient, doublePattern_def]

theorem doublePattern_sublist_of_le {m n : ℕ} (h : m ≤ n) (e : WordDir) :
    doublePattern m e <+ doublePattern n e := by
  rw [doublePattern_def, doublePattern_def]
  exact sublist_orient (blockRepeatPattern_sublist_of_le 1 h) e

/-- Every double monotone pattern `(0011⋯nn)^e` is a Cayley permutation. -/
theorem isCayleyPerm_doublePattern (n : ℕ) (e : WordDir) : (doublePattern n e).IsCayleyPerm := by
  rw [doublePattern_def]
  exact isCayleyPerm_blockRepeatPattern_orient 1 n e

theorem containsPattern_doublePattern_rev_iff {α : Type*} [LinearOrder α] {w : List α} {n : ℕ} :
    w.ContainsPattern (doublePattern n .rev) ↔ w.reverse.ContainsPattern (doublePattern n .id) := by
  rw [← containsPattern_reverse_iff, reverse_doublePattern, WordDir.flip_rev]

/-- Increasing word `012⋯n` of length `n + 1`. -/
def incWord (n : ℕ) : List ℕ := List.range (n + 1)

theorem incWord_def (n : ℕ) : incWord n = List.range (n + 1) := by rfl

@[simp, grind =] theorem length_incWord (n : ℕ) : (incWord n).length = n + 1 := by
  rw [incWord_def]; exact List.length_range
@[simp, grind =] theorem mem_incWord {n x : ℕ} : x ∈ incWord n ↔ x ≤ n := by
  rw [incWord_def, List.mem_range, Nat.lt_succ_iff]
@[simp, grind =]
theorem toFinset_incWord (n : ℕ) : (incWord n).toFinset = Finset.range (n + 1) := by
  ext x; simp
@[simp, grind =] theorem count_incWord (n x : ℕ) :
    (incWord n).count x = if x ≤ n then 1 else 0 := by
  rw [incWord_def, List.count_range]; split_ifs <;> omega

theorem nodup_incWord (n : ℕ) : (incWord n).Nodup := by
  rw [incWord_def]; exact List.nodup_range

theorem isStrictlyIncreasing_incWord (n : ℕ) : IsStrictlyIncreasing (incWord n) := by
  rw [isStrictlyIncreasing_iff_get, incWord_def]
  intro i j hij
  simp only [get_eq_getElem, List.getElem_range]
  exact hij

theorem isStrictlyDecreasing_incWord_reverse (n : ℕ) :
    IsStrictlyDecreasing (incWord n).reverse :=
  isStrictlyDecreasing_reverse_iff.mpr (isStrictlyIncreasing_incWord n)

@[simp, grind =]
theorem getElem_incWord (n i : ℕ) (hi : i < (incWord n).length) : (incWord n)[i] = i := by
  simp only [incWord_def, List.getElem_range]

theorem getElem_incWord_orient (n : ℕ) (e : WordDir) (i : ℕ)
    (hi : i < (orient (incWord n) e).length) :
    (orient (incWord n) e)[i] =
      (e.applyFin (⟨i, by simpa using hi⟩ : Fin (n + 1))).val := by
  cases e with
  | id =>
    change (orient (incWord n) .id)[i]'hi = i
    simp [getElem_incWord]
  | rev =>
    have hi' : i < (incWord n).length := by simpa using hi
    change (orient (incWord n) .rev)[i]'hi =
      (WordDir.rev.applyFin (⟨i, by simpa using hi'⟩ : Fin (n + 1))).val
    simp only [orient_rev, getElem_reverse, getElem_incWord, length_incWord, WordDir.applyFin_rev,
      Fin.val_rev]
    omega

theorem incWord_sublist_of_le {m n : ℕ} (h : m ≤ n) : incWord m <+ incWord n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact Sublist.refl _
  | succ d ih =>
    rw [incWord_def]
    change incWord m <+ List.range (m + d + 1 + 1)
    rw [List.range_succ]
    exact ih.trans (List.sublist_append_left _ _)

/-- Every increasing word `012⋯n` is a Cayley permutation. -/
theorem isCayleyPerm_incWord (n : ℕ) : (incWord n).IsCayleyPerm := by
  rw [isCayleyPerm_iff_toFinset_eq_range, toFinset_incWord, Finset.card_range]

/-- Bimonotone pattern $(012\cdots n)^{e_1}(012\cdots n)^{e_2}$ of length $2n + 2$. -/
def biMonotonePattern (n : ℕ) (e₁ e₂ : WordDir) : List ℕ :=
  orient (incWord n) e₁ ++ orient (incWord n) e₂

theorem biMonotonePattern_def (n : ℕ) (e₁ e₂ : WordDir) :
    biMonotonePattern n e₁ e₂ = orient (incWord n) e₁ ++ orient (incWord n) e₂ := by rfl

@[simp, grind =] theorem length_biMonotonePattern (n : ℕ) (e₁ e₂ : WordDir) :
    (biMonotonePattern n e₁ e₂).length = 2 * n + 2 := by
  rw [biMonotonePattern_def, length_append, length_orient, length_orient, length_incWord]; omega
@[simp, grind =] theorem mem_biMonotonePattern {n x : ℕ} {e₁ e₂ : WordDir} :
    x ∈ biMonotonePattern n e₁ e₂ ↔ x ≤ n := by simp [biMonotonePattern_def]
@[simp, grind =] theorem toFinset_biMonotonePattern (n : ℕ) (e₁ e₂ : WordDir) :
    (biMonotonePattern n e₁ e₂).toFinset = Finset.range (n + 1) := by ext x; simp
@[simp, grind =] theorem count_biMonotonePattern (n : ℕ) (e₁ e₂ : WordDir) (x : ℕ) :
    (biMonotonePattern n e₁ e₂).count x = if x ≤ n then 2 else 0 := by
  rw [biMonotonePattern_def, count_append, count_orient, count_orient, count_incWord]
  split_ifs <;> simp
@[simp, grind =] theorem reverse_biMonotonePattern (n : ℕ) (e₁ e₂ : WordDir) :
    (biMonotonePattern n e₁ e₂).reverse = biMonotonePattern n e₂.flip e₁.flip := by
  rw [biMonotonePattern_def, reverse_append, reverse_orient, reverse_orient, biMonotonePattern_def]

theorem biMonotonePattern_sublist_of_le {m n : ℕ} (h : m ≤ n) (e₁ e₂ : WordDir) :
    biMonotonePattern m e₁ e₂ <+ biMonotonePattern n e₁ e₂ :=
  (sublist_orient (incWord_sublist_of_le h) e₁).append (sublist_orient (incWord_sublist_of_le h) e₂)

/-- Every bimonotone pattern $(012\cdots n)^{e_1}(012\cdots n)^{e_2}$ is a Cayley permutation. -/
theorem isCayleyPerm_biMonotonePattern (n : ℕ) (e₁ e₂ : WordDir) :
    (biMonotonePattern n e₁ e₂).IsCayleyPerm := by
  rw [isCayleyPerm_iff_toFinset_eq_range, toFinset_biMonotonePattern, Finset.card_range]

theorem containsPattern_biMonotonePattern_rev_iff {α : Type*} [LinearOrder α]
    {w : List α} {n : ℕ} {e₁ e₂ : WordDir} :
    w.ContainsPattern (biMonotonePattern n e₁ e₂) ↔
      w.reverse.ContainsPattern (biMonotonePattern n e₂.flip e₁.flip) := by
  rw [← containsPattern_reverse_iff, reverse_biMonotonePattern]

/-- A word `w` contains one of the seven unavoidable repeat patterns of parameters `(k, n)`:
$0^{k+2}$, $(0011\cdots nn)^e$, or $(012\cdots n)^{e_1}(012\cdots n)^{e_2}$. -/
def ContainsUnavoidableRepeatPattern {α : Type*} [LinearOrder α]
    (k n : ℕ) (w : List α) : Prop :=
  w.ContainsPattern (constPattern (k + 2)) ∨
    (∃ e : WordDir, w.ContainsPattern (doublePattern n e)) ∨
    (∃ e₁ e₂ : WordDir, w.ContainsPattern (biMonotonePattern n e₁ e₂))

theorem containsUnavoidableRepeatPattern_def {α : Type*} [LinearOrder α]
    (k n : ℕ) (w : List α) :
    ContainsUnavoidableRepeatPattern k n w ↔
      w.ContainsPattern (constPattern (k + 2)) ∨
        (∃ e : WordDir, w.ContainsPattern (doublePattern n e)) ∨
        (∃ e₁ e₂ : WordDir, w.ContainsPattern (biMonotonePattern n e₁ e₂)) := Iff.rfl

@[simp, grind =]
theorem containsUnavoidableRepeatPattern_iff {α : Type*} [LinearOrder α]
    {k n : ℕ} {w : List α} :
    ContainsUnavoidableRepeatPattern k n w ↔
      w.ContainsPattern (constPattern (k + 2)) ∨
        (∃ e : WordDir, w.ContainsPattern (doublePattern n e)) ∨
        (∃ e₁ e₂ : WordDir, w.ContainsPattern (biMonotonePattern n e₁ e₂)) := Iff.rfl

private lemma exists_biMonotonePattern_reverse_iff {α : Type*} [LinearOrder α]
    (n : ℕ) (w : List α) :
    (∃ e₁ e₂ : WordDir, w.reverse.ContainsPattern (biMonotonePattern n e₁ e₂)) ↔
      ∃ e₁ e₂ : WordDir, w.ContainsPattern (biMonotonePattern n e₁ e₂) := by
  constructor <;> rintro ⟨e₁, e₂, h⟩ <;> refine ⟨e₂.flip, e₁.flip, ?_⟩
  · rw [← WordDir.flip_flip e₁, ← WordDir.flip_flip e₂, ← reverse_biMonotonePattern,
      containsPattern_reverse_iff] at h
    exact h
  · rw [← reverse_biMonotonePattern, containsPattern_reverse_iff]
    exact h

theorem containsUnavoidableRepeatPattern_reverse_iff {α : Type*} [LinearOrder α]
    (k n : ℕ) (w : List α) :
    ContainsUnavoidableRepeatPattern k n w.reverse ↔ ContainsUnavoidableRepeatPattern k n w := by
  simp only [containsUnavoidableRepeatPattern_iff]
  have hc : w.reverse.ContainsPattern (constPattern (k + 2)) ↔
      w.ContainsPattern (constPattern (k + 2)) := by
    have hrev : (constPattern (k + 2)).reverse = constPattern (k + 2) := by
      simp [constPattern_def]
    conv_lhs => rw [← hrev, containsPattern_reverse_iff]
  have hd : (∃ e : WordDir, w.reverse.ContainsPattern (doublePattern n e)) ↔
      ∃ e : WordDir, w.ContainsPattern (doublePattern n e) := by
    constructor <;> rintro ⟨e, he⟩ <;> refine ⟨e.flip, ?_⟩
    · rw [← WordDir.flip_flip e, ← reverse_doublePattern, containsPattern_reverse_iff] at he
      exact he
    · rw [← reverse_doublePattern, containsPattern_reverse_iff]; exact he
  rw [hc, hd, exists_biMonotonePattern_reverse_iff]

/-- Asymmetric variant of the seven unavoidable repeat patterns with independent length parameters
`x₁, x₂, y₁, y₂, z₁, z₂`. -/
def ContainsAsymmetricRepeatPattern {α : Type*} [LinearOrder α]
    (k x₁ x₂ y₁ y₂ z₁ z₂ : ℕ) (w : List α) : Prop :=
  w.ContainsPattern (constPattern (k + 2)) ∨
    w.ContainsPattern (doublePattern x₁ .id) ∨
    w.ContainsPattern (doublePattern x₂ .rev) ∨
    w.ContainsPattern (biMonotonePattern y₁ .id .id) ∨
    w.ContainsPattern (biMonotonePattern y₂ .id .rev) ∨
    w.ContainsPattern (biMonotonePattern z₁ .rev .id) ∨
    w.ContainsPattern (biMonotonePattern z₂ .rev .rev)

theorem containsAsymmetricRepeatPattern_def {α : Type*} [LinearOrder α]
    (k x₁ x₂ y₁ y₂ z₁ z₂ : ℕ) (w : List α) :
    ContainsAsymmetricRepeatPattern k x₁ x₂ y₁ y₂ z₁ z₂ w ↔
      w.ContainsPattern (constPattern (k + 2)) ∨
        w.ContainsPattern (doublePattern x₁ .id) ∨
        w.ContainsPattern (doublePattern x₂ .rev) ∨
        w.ContainsPattern (biMonotonePattern y₁ .id .id) ∨
        w.ContainsPattern (biMonotonePattern y₂ .id .rev) ∨
        w.ContainsPattern (biMonotonePattern z₁ .rev .id) ∨
        w.ContainsPattern (biMonotonePattern z₂ .rev .rev) := Iff.rfl

@[simp, grind =]
theorem containsAsymmetricRepeatPattern_iff {α : Type*} [LinearOrder α]
    {k x₁ x₂ y₁ y₂ z₁ z₂ : ℕ} {w : List α} :
    ContainsAsymmetricRepeatPattern k x₁ x₂ y₁ y₂ z₁ z₂ w ↔
      w.ContainsPattern (constPattern (k + 2)) ∨
        w.ContainsPattern (doublePattern x₁ .id) ∨
        w.ContainsPattern (doublePattern x₂ .rev) ∨
        w.ContainsPattern (biMonotonePattern y₁ .id .id) ∨
        w.ContainsPattern (biMonotonePattern y₂ .id .rev) ∨
        w.ContainsPattern (biMonotonePattern z₁ .rev .id) ∨
        w.ContainsPattern (biMonotonePattern z₂ .rev .rev) := Iff.rfl

/-- Diagonal equivalence: specializing all six pattern lengths in `ContainsAsymmetricRepeatPattern`
to `n` recovers `ContainsUnavoidableRepeatPattern k n`. -/
theorem containsAsymmetricRepeatPattern_diag_iff {α : Type*} [LinearOrder α]
    (k n : ℕ) (w : List α) :
    ContainsAsymmetricRepeatPattern k n n n n n n w ↔
      ContainsUnavoidableRepeatPattern k n w := by
  simp only [containsAsymmetricRepeatPattern_iff, containsUnavoidableRepeatPattern_iff,
    WordDir.exists_iff]
  tauto

/-- Uniform multiplicity-`(k + 1)` pattern family: $(0^{k+1}1^{k+1}\cdots n^{k+1})^e$ or
$(012\cdots n)^{e_1}(012\cdots n)^{e_2}$. -/
def ContainsUniformRepeatPattern {α : Type*} [LinearOrder α]
    (k n : ℕ) (w : List α) : Prop :=
  (∃ e : WordDir, w.ContainsPattern (orient (blockRepeatPattern k n) e)) ∨
    (∃ e₁ e₂ : WordDir, w.ContainsPattern (biMonotonePattern n e₁ e₂))

theorem containsUniformRepeatPattern_def {α : Type*} [LinearOrder α]
    (k n : ℕ) (w : List α) :
    ContainsUniformRepeatPattern k n w ↔
      (∃ e : WordDir, w.ContainsPattern (orient (blockRepeatPattern k n) e)) ∨
        (∃ e₁ e₂ : WordDir, w.ContainsPattern (biMonotonePattern n e₁ e₂)) := Iff.rfl

@[simp, grind =]
theorem containsUniformRepeatPattern_iff {α : Type*} [LinearOrder α]
    {k n : ℕ} {w : List α} :
    ContainsUniformRepeatPattern k n w ↔
      (∃ e : WordDir, w.ContainsPattern (orient (blockRepeatPattern k n) e)) ∨
        (∃ e₁ e₂ : WordDir, w.ContainsPattern (biMonotonePattern n e₁ e₂)) := Iff.rfl

theorem containsUniformRepeatPattern_reverse_iff {α : Type*} [LinearOrder α]
    (k n : ℕ) (w : List α) :
    ContainsUniformRepeatPattern k n w.reverse ↔ ContainsUniformRepeatPattern k n w := by
  simp only [containsUniformRepeatPattern_iff]
  have hd : (∃ e : WordDir, w.reverse.ContainsPattern (orient (blockRepeatPattern k n) e)) ↔
      ∃ e : WordDir, w.ContainsPattern (orient (blockRepeatPattern k n) e) := by
    constructor <;> rintro ⟨e, he⟩ <;> refine ⟨e.flip, ?_⟩
    · rw [← WordDir.flip_flip e, ← reverse_orient, containsPattern_reverse_iff] at he; exact he
    · rw [← reverse_orient, containsPattern_reverse_iff]; exact he
  rw [hd, exists_biMonotonePattern_reverse_iff]

/-- At `k = 1`, `ContainsUniformRepeatPattern 1 n w` reduces to the non-constant unavoidable repeat
patterns `(0011⋯nn)^e` and `(012⋯n)^{e₁}(012⋯n)^{e₂}`. -/
theorem containsUniformRepeatPattern_one_iff {α : Type*} [LinearOrder α]
    (n : ℕ) (w : List α) :
    ContainsUniformRepeatPattern 1 n w ↔
      (∃ e : WordDir, w.ContainsPattern (doublePattern n e)) ∨
        (∃ e₁ e₂ : WordDir, w.ContainsPattern (biMonotonePattern n e₁ e₂)) := by
  simp [containsUniformRepeatPattern_iff, doublePattern_def]

/-- For `1 ≤ k`, any word containing a uniform multiplicity-`(k + 1)` repeat pattern also
contains an unavoidable repeat pattern of parameters `(k, n)`. -/
theorem containsUnavoidableRepeatPattern_of_uniform {α : Type*} [LinearOrder α]
    {k n : ℕ} (hk : 1 ≤ k) {w : List α} (h : ContainsUniformRepeatPattern k n w) :
    ContainsUnavoidableRepeatPattern k n w := by
  rcases h with ⟨e, he⟩ | hbi
  · exact Or.inr (Or.inl ⟨e, containsPattern_of_sublist_right he
      (sublist_orient (blockRepeatPattern_sublist_of_le_left hk n) e)⟩)
  · exact Or.inr (Or.inr hbi)

section Section1Benchmarks

/-- Benchmark (Section 1): `[1, 3, 0, 4, 3, 1, 3, 4]` contains `[1, 1, 0, 1]` via `[3, 3, 1, 3]`. -/
theorem containsPattern_benchmark_13043134 :
    ([1, 3, 0, 4, 3, 1, 3, 4] : List ℕ).ContainsPattern [1, 1, 0, 1] := by
  rw [containsPattern_iff_exists_sublist_cayleyStandardize (by rw [isCayleyPerm_def]; decide)]
  exact ⟨[3, 3, 1, 3], by decide, by decide⟩

/-- Benchmark: `doublePattern 2 .id = [0, 0, 1, 1, 2, 2]`. -/
theorem doublePattern_two_id : doublePattern 2 .id = [0, 0, 1, 1, 2, 2] := by
  rw [doublePattern_id, blockRepeatPattern_def]; decide

/-- Benchmark: `doublePattern 2 .rev = [2, 2, 1, 1, 0, 0]`. -/
theorem doublePattern_two_rev : doublePattern 2 .rev = [2, 2, 1, 1, 0, 0] := by
  rw [doublePattern_rev, blockRepeatPattern_def]; decide

/-- Benchmark: `biMonotonePattern 2 .id .rev = [0, 1, 2, 2, 1, 0]`. -/
theorem biMonotonePattern_two_id_rev :
    biMonotonePattern 2 .id .rev = [0, 1, 2, 2, 1, 0] := by
  rw [biMonotonePattern_def, orient_id, orient_rev, incWord_def]; decide

/-- Benchmark: `biMonotonePattern 2 .rev .id = [2, 1, 0, 0, 1, 2]`. -/
theorem biMonotonePattern_two_rev_id :
    biMonotonePattern 2 .rev .id = [2, 1, 0, 0, 1, 2] := by
  rw [biMonotonePattern_def, orient_rev, orient_id, incWord_def]; decide

end Section1Benchmarks

end Patterns

end Papers.arxiv_2510_23573

end
