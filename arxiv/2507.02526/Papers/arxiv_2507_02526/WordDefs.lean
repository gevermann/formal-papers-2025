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

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Finite Words, Word Operations, and Symmetry Predicates

Foundational combinatorics on finite words `Fin n → α` for the study of $k$-ary orientable
sequences (`arXiv:2507.02526v1`, Chris J. Mitchell and Peter R. Wild, *New orientable sequences*,
Lean with standard axioms):

1. **Finite word operations (`Fin n → α`)**:
   word reversal `reverseWord` and its involutive equivalence `reverseWordEquiv`; prefix and suffix
   projections `wordPrefix` and `wordSuffix`; prepend/append constructors `consWord` and `snocWord`;
   overlap uniqueness `eq_of_wordPrefix_eq_of_wordSuffix_eq`; and modular periodicity helpers
   `word_apply_mul_add_eq` and `word_apply_mod_eq`.
2. **Word symmetry and pattern predicates**:
   `IsUniformWord`, `IsAlternatingWord`, `IsSymmetricWord`, `IsAsymmetricWord`,
   `IsLeftSemiSymmetric`, and `IsRightSemiSymmetric`, with index-level characterizations, reversal
   and negation invariance, and `DecidablePred` instances.

## Main declarations

- `reverseWord`, `reverseWordEquiv`, `wordPrefix`, `wordSuffix`, `consWord`, `snocWord`,
  `eq_of_wordPrefix_eq_of_wordSuffix_eq`, `word_apply_mul_add_eq`, `word_apply_mod_eq`
- `IsUniformWord`, `IsAlternatingWord`, `IsSymmetricWord`, `IsAsymmetricWord`,
  `IsLeftSemiSymmetric`, `IsRightSemiSymmetric`

## Source correspondence

Formalizes the finite-word definitions of `arXiv:2507.02526`
(`Orientable_tuple_construction_250703_w_bbl.tex`, `arXiv:2507.02526v1`):
- Section 1.2 (lines 115–121): tuple reversal `reverseWord` and entrywise negation.
- Section 2.1 (lines 184–201): `IsUniformWord` (Definition 2.1), `IsAlternatingWord`
  (Definition 2.2), and `IsSymmetricWord` / `IsAsymmetricWord` (Definition 2.3).
- Section 2.2 (lines 258–267): `IsLeftSemiSymmetric` and `IsRightSemiSymmetric`
  (Definition 2.8).

## Formalization notes

Formalization note on Section 2.1 Definition 2.2 (lines 190–195 of `arXiv:2507.02526v1`):
- Definition 2.2 writes the index bound $2i + 1 \le n - 1$ after both $a_{2i} = c_0$ and
  $a_{2i+1} = c_1$; as used in Lemma 2.10 (line 306) and Lemma 2.19(v) (line 537), even and odd
  indices range separately over $2i < n$ and $2i + 1 < n$ (`isAlternatingWord_iff_even_odd`).
-/

@[expose] public section

open Function

namespace Papers.arxiv_2507_02526

/-! ### 1. Finite Words (`Fin n → α`) -/

section FiniteWords
variable {α : Type*}

/-- The reversal `u^R = (u_{n-1}, u_{n-2}, ..., u_0)` of an `n`-letter word `u : Fin n → α`. -/
def reverseWord {n : ℕ} (u : Fin n → α) : Fin n → α := u ∘ Fin.rev
lemma reverseWord_def {n : ℕ} (u : Fin n → α) : reverseWord u = u ∘ Fin.rev := rfl
@[simp, grind =] theorem reverseWord_apply {n : ℕ} (u : Fin n → α) (i : Fin n) :
    reverseWord u i = u i.rev := rfl

/-- Explicit index evaluation of `reverseWord u` at `⟨i, hi⟩`. -/
theorem reverseWord_apply_mk {n : ℕ} (u : Fin n → α) (i : ℕ) (hi : i < n) :
    reverseWord u ⟨i, hi⟩ = u ⟨n - 1 - i, by omega⟩ := by
  rw [reverseWord_apply]; congr 1; ext; simp [Fin.val_rev]; omega

@[simp, grind =] theorem reverseWord_reverseWord {n : ℕ} (u : Fin n → α) :
    reverseWord (reverseWord u) = u := by ext i; simp
/-- Word reversal is an involution on `Fin n → α`. -/
theorem reverseWord_involutive {n : ℕ} : Involutive (reverseWord (α := α) (n := n)) :=
  reverseWord_reverseWord
/-- Word reversal is bijective on `Fin n → α`. -/
theorem reverseWord_bijective {n : ℕ} : Bijective (reverseWord (α := α) (n := n)) :=
  reverseWord_involutive.bijective
/-- Word reversal is injective on `Fin n → α`. -/
theorem reverseWord_injective {n : ℕ} : Injective (reverseWord (α := α) (n := n)) :=
  reverseWord_involutive.injective
/-- Word reversal is surjective on `Fin n → α`. -/
theorem reverseWord_surjective {n : ℕ} : Surjective (reverseWord (α := α) (n := n)) :=
  reverseWord_involutive.surjective
@[simp] theorem reverseWord_inj {n : ℕ} {u v : Fin n → α} :
    reverseWord u = reverseWord v ↔ u = v := reverseWord_injective.eq_iff
/-- Symmetry of equality up to `reverseWord`. -/
theorem reverseWord_eq_iff {n : ℕ} {u v : Fin n → α} :
    reverseWord u = v ↔ u = reverseWord v := reverseWord_involutive.eq_iff

/-- Word reversal packaged as a self-equivalence of `Fin n → α`. -/
def reverseWordEquiv (α : Type*) (n : ℕ) : (Fin n → α) ≃ (Fin n → α) where
  toFun := reverseWord
  invFun := reverseWord
  left_inv := reverseWord_reverseWord
  right_inv := reverseWord_reverseWord
@[simp] theorem reverseWordEquiv_apply {n : ℕ} (u : Fin n → α) :
    reverseWordEquiv α n u = reverseWord u := rfl
@[simp] theorem reverseWordEquiv_symm_apply {n : ℕ} (u : Fin n → α) :
    (reverseWordEquiv α n).symm u = reverseWord u := rfl
@[simp] theorem neg_reverseWord [Neg α] {n : ℕ} (u : Fin n → α) :
    -(reverseWord u) = reverseWord (-u) := rfl
/-- Commutation of `reverseWord` with pointwise negation. -/
theorem reverseWord_neg [Neg α] {n : ℕ} (u : Fin n → α) :
    reverseWord (-u) = -(reverseWord u) := rfl

/-- The length-`(n - 1)` prefix `(u_0, ..., u_{n-2})` of `u : Fin n → α`. -/
def wordPrefix {n : ℕ} (u : Fin n → α) : Fin (n - 1) → α := fun i ↦ u ⟨i.1, by omega⟩
lemma wordPrefix_def {n : ℕ} (u : Fin n → α) :
    wordPrefix u = fun i ↦ u ⟨i.1, by omega⟩ := rfl
@[simp, grind =] theorem wordPrefix_apply {n : ℕ} (u : Fin n → α) (i : Fin (n - 1)) :
    wordPrefix u i = u ⟨i.1, by omega⟩ := rfl

/-- The length-`(n - 1)` suffix `(u_1, ..., u_{n-1})` of `u : Fin n → α`. -/
def wordSuffix {n : ℕ} (u : Fin n → α) : Fin (n - 1) → α := fun i ↦ u ⟨i.1 + 1, by omega⟩
lemma wordSuffix_def {n : ℕ} (u : Fin n → α) :
    wordSuffix u = fun i ↦ u ⟨i.1 + 1, by omega⟩ := rfl
@[simp, grind =] theorem wordSuffix_apply {n : ℕ} (u : Fin n → α) (i : Fin (n - 1)) :
    wordSuffix u i = u ⟨i.1 + 1, by omega⟩ := rfl

/-- Prepend a symbol `s` to `y : Fin (n - 1) → α` to form a word `Fin n → α`. -/
def consWord {n : ℕ} (s : α) (y : Fin (n - 1) → α) : Fin n → α :=
  fun j ↦ if hj : j.1 = 0 then s else y ⟨j.1 - 1, by omega⟩
lemma consWord_def {n : ℕ} (s : α) (y : Fin (n - 1) → α) :
    consWord s y = fun j ↦ if hj : j.1 = 0 then s else y ⟨j.1 - 1, by omega⟩ := rfl
theorem consWord_apply {n : ℕ} (s : α) (y : Fin (n - 1) → α) (j : Fin n) :
    consWord s y j = if hj : j.1 = 0 then s else y ⟨j.1 - 1, by omega⟩ := rfl
@[simp] theorem consWord_zero {n : ℕ} [NeZero n] (s : α) (y : Fin (n - 1) → α) :
    consWord s y 0 = s := by simp [consWord_apply]
@[simp] theorem consWord_mk_zero {n : ℕ} (hn : 0 < n) (s : α) (y : Fin (n - 1) → α) :
    consWord s y ⟨0, hn⟩ = s := rfl
@[simp] theorem consWord_mk_succ {n : ℕ} (s : α) (y : Fin (n - 1) → α) (i : ℕ) (hi : i + 1 < n) :
    consWord s y ⟨i + 1, hi⟩ = y ⟨i, by omega⟩ := by simp [consWord_apply]

/-- Append a symbol `t` to `x : Fin (n - 1) → α` to form a word `Fin n → α`. -/
def snocWord {n : ℕ} (x : Fin (n - 1) → α) (t : α) : Fin n → α :=
  fun j ↦ if hj : j.1 < n - 1 then x ⟨j.1, hj⟩ else t
lemma snocWord_def {n : ℕ} (x : Fin (n - 1) → α) (t : α) :
    snocWord x t = fun j ↦ if hj : j.1 < n - 1 then x ⟨j.1, hj⟩ else t := rfl
theorem snocWord_apply {n : ℕ} (x : Fin (n - 1) → α) (t : α) (j : Fin n) :
    snocWord x t j = if hj : j.1 < n - 1 then x ⟨j.1, hj⟩ else t := rfl
@[simp] theorem snocWord_mk_of_lt {n : ℕ} (x : Fin (n - 1) → α) (t : α) (i : ℕ) (hi : i < n - 1) :
    snocWord x t ⟨i, by omega⟩ = x ⟨i, hi⟩ := by simp [snocWord_apply, hi]
@[simp] theorem snocWord_last {n : ℕ} (hn : 1 ≤ n) (x : Fin (n - 1) → α) (t : α) :
    snocWord x t ⟨n - 1, by omega⟩ = t := by simp [snocWord_apply]

/-- On words of length `d + 1`, `wordPrefix` agrees with `Fin.init`. -/
theorem wordPrefix_eq_init {d : ℕ} (u : Fin (d + 1) → α) : wordPrefix u = Fin.init u := rfl
/-- On words of length `d + 1`, `wordSuffix` agrees with `Fin.tail`. -/
theorem wordSuffix_eq_tail {d : ℕ} (u : Fin (d + 1) → α) : wordSuffix u = Fin.tail u := rfl

@[simp, grind =] theorem wordPrefix_reverseWord {n : ℕ} (u : Fin n → α) :
    wordPrefix (reverseWord u) = reverseWord (wordSuffix u) := by
  ext i; simp only [wordPrefix_apply, reverseWord_apply, wordSuffix_apply, Fin.rev]
  congr 1; ext; dsimp; omega

@[simp, grind =] theorem wordSuffix_reverseWord {n : ℕ} (u : Fin n → α) :
    wordSuffix (reverseWord u) = reverseWord (wordPrefix u) := by
  ext i; simp only [wordSuffix_apply, reverseWord_apply, wordPrefix_apply, Fin.rev]
  congr 1; ext; dsimp; omega

/-- Reversing `u` swaps `Fin.init` and `Fin.tail`. -/
theorem init_reverseWord {d : ℕ} (u : Fin (d + 1) → α) :
    Fin.init (reverseWord u) = reverseWord (Fin.tail u) := wordPrefix_reverseWord u
/-- Reversing `u` swaps `Fin.tail` and `Fin.init`. -/
theorem tail_reverseWord {d : ℕ} (u : Fin (d + 1) → α) :
    Fin.tail (reverseWord u) = reverseWord (Fin.init u) := wordSuffix_reverseWord u

@[simp, grind =] theorem wordPrefix_neg [Neg α] {n : ℕ} (u : Fin n → α) :
    wordPrefix (-u) = -wordPrefix u := rfl
@[simp, grind =] theorem wordSuffix_neg [Neg α] {n : ℕ} (u : Fin n → α) :
    wordSuffix (-u) = -wordSuffix u := rfl
@[simp] theorem neg_consWord [Neg α] {n : ℕ} (s : α) (y : Fin (n - 1) → α) :
    -consWord s y = consWord (-s) (-y) := by
  ext j; simp only [Pi.neg_apply, consWord_apply]; split_ifs <;> rfl
@[simp] theorem neg_snocWord [Neg α] {n : ℕ} (x : Fin (n - 1) → α) (t : α) :
    -snocWord x t = snocWord (-x) (-t) := by
  ext j; simp only [Pi.neg_apply, snocWord_apply]; split_ifs <;> rfl
@[simp, grind =] theorem wordSuffix_consWord {n : ℕ} (s : α) (y : Fin (n - 1) → α) :
    wordSuffix (consWord s y) = y := by ext i; simp [wordSuffix_apply, consWord_apply]
@[simp, grind =] theorem wordPrefix_snocWord {n : ℕ} (x : Fin (n - 1) → α) (t : α) :
    wordPrefix (snocWord x t) = x := by ext i; simp [wordPrefix_apply, snocWord_apply, i.2]

@[simp] theorem reverseWord_consWord {n : ℕ} (s : α) (y : Fin (n - 1) → α) :
    reverseWord (consWord s y) = snocWord (reverseWord y) s := by
  ext j; simp only [reverseWord_apply, consWord_apply, snocWord_apply, Fin.rev]
  split_ifs with h₁ h₂ h₂
  · omega
  · rfl
  · congr 1; ext; dsimp; omega
  · omega

@[simp] theorem reverseWord_snocWord {n : ℕ} (x : Fin (n - 1) → α) (t : α) :
    reverseWord (snocWord x t) = consWord t (reverseWord x) := by
  rw [reverseWord_eq_iff, reverseWord_consWord, reverseWord_reverseWord]

@[simp] theorem consWord_zero_wordSuffix {n : ℕ} [NeZero n] (u : Fin n → α) :
    consWord (u 0) (wordSuffix u) = u := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  ext ⟨j, hj⟩; rcases j with _ | j' <;> simp [consWord_apply]

/-- Reconstructing `u` from its initial entry `u ⟨0, _⟩` and `wordSuffix u` when `1 ≤ n`. -/
theorem consWord_mk_zero_wordSuffix {n : ℕ} (hn : 1 ≤ n) (u : Fin n → α) :
    consWord (u ⟨0, hn⟩) (wordSuffix u) = u := by
  have : NeZero n := ⟨by omega⟩
  exact consWord_zero_wordSuffix u

@[simp] theorem snocWord_wordPrefix_last {n : ℕ} (hn : 1 ≤ n) (u : Fin n → α) :
    snocWord (wordPrefix u) (u ⟨n - 1, by omega⟩) = u := by
  ext ⟨j, hj⟩; simp only [snocWord_apply, wordPrefix_apply]
  split_ifs with hlt
  · rfl
  · congr 1; ext; dsimp; omega

/-- Joint injectivity of `consWord` for `1 ≤ n`. -/
theorem consWord_inj {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ : α} {y₁ y₂ : Fin (n - 1) → α} :
    consWord s₁ y₁ = consWord s₂ y₂ ↔ s₁ = s₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨by simpa using congrFun h ⟨0, hn⟩, by simpa using congrArg wordSuffix h⟩,
    fun ⟨hs, hy⟩ ↦ by rw [hs, hy]⟩

/-- Joint injectivity of `snocWord` for `1 ≤ n`. -/
theorem snocWord_inj {n : ℕ} (hn : 1 ≤ n) {x₁ x₂ : Fin (n - 1) → α} {t₁ t₂ : α} :
    snocWord x₁ t₁ = snocWord x₂ t₂ ↔ x₁ = x₂ ∧ t₁ = t₂ := by
  refine ⟨fun h ↦ ⟨by simpa using congrArg wordPrefix h,
    by simpa [snocWord_last hn] using congrFun h ⟨n - 1, by omega⟩⟩,
    fun ⟨hx, ht⟩ ↦ by rw [hx, ht]⟩

/-- For `2 ≤ n`, any word `u : Fin n → α` is uniquely determined by its length-`(n - 1)` prefix and
suffix. -/
theorem eq_of_wordPrefix_eq_of_wordSuffix_eq {n : ℕ} (hn : 2 ≤ n) {u₁ u₂ : Fin n → α}
    (h₁ : wordPrefix u₁ = wordPrefix u₂) (h₂ : wordSuffix u₁ = wordSuffix u₂) : u₁ = u₂ := by
  ext ⟨j, hj⟩; by_cases hlt : j < n - 1
  · exact congrFun h₁ ⟨j, hlt⟩
  · obtain rfl : j = (n - 2) + 1 := by omega
    exact congrFun h₂ ⟨n - 2, by omega⟩

/-- Characterization of word equality by prefix and suffix equality for `2 ≤ n`. -/
theorem wordPrefix_and_wordSuffix_eq_iff {n : ℕ} (hn : 2 ≤ n) {u₁ u₂ : Fin n → α} :
    (wordPrefix u₁ = wordPrefix u₂ ∧ wordSuffix u₁ = wordSuffix u₂) ↔ u₁ = u₂ :=
  ⟨fun ⟨h₁, h₂⟩ ↦ eq_of_wordPrefix_eq_of_wordSuffix_eq hn h₁ h₂, fun h ↦ ⟨h ▸ rfl, h ▸ rfl⟩⟩

/-- For `1 ≤ d`, a word `u : Fin (d + 1) → α` is uniquely determined by `Fin.init u` and
`Fin.tail u`. -/
theorem eq_of_init_eq_of_tail_eq {d : ℕ} (hd : 1 ≤ d) {u₁ u₂ : Fin (d + 1) → α}
    (h₁ : Fin.init u₁ = Fin.init u₂) (h₂ : Fin.tail u₁ = Fin.tail u₂) : u₁ = u₂ :=
  eq_of_wordPrefix_eq_of_wordSuffix_eq (by omega) h₁ h₂

/-- Shift-periodicity helper: if `w ⟨i, _⟩ = w ⟨i + p, _⟩` for all `i + p < m`, then
`w ⟨p * q + r, _⟩ = w ⟨r, _⟩`. -/
theorem word_apply_mul_add_eq {m p : ℕ} {w : Fin m → α}
    (hstep : ∀ (i : ℕ) (hi : i + p < m), w ⟨i, by omega⟩ = w ⟨i + p, hi⟩) :
    ∀ (q r : ℕ) (hqr : p * q + r < m), w ⟨p * q + r, hqr⟩ = w ⟨r, by omega⟩
  | 0, r, hqr => by simp
  | q + 1, r, hqr => by
    have h1 : p * (q + 1) + r = (p * q + r) + p := by rw [Nat.mul_add, mul_one]; omega
    have hlt : (p * q + r) + p < m := h1 ▸ hqr
    calc w ⟨p * (q + 1) + r, hqr⟩
      _ = w ⟨(p * q + r) + p, hlt⟩ := congrArg w (Fin.ext h1)
      _ = w ⟨p * q + r, by omega⟩ := (hstep (p * q + r) hlt).symm
      _ = w ⟨r, by omega⟩ := word_apply_mul_add_eq hstep q r (by omega)

/-- Modular evaluation helper for `p`-periodic templates on `Fin n → α`. -/
theorem word_apply_mod_eq {n p : ℕ} {e : Fin n → α} {c : Fin p → α}
    (hc : ∀ (i : ℕ) (j : Fin p) (h : p * i + j.1 < n), e ⟨p * i + j.1, h⟩ = c j)
    (m : ℕ) (hm : m < n) (j : Fin p) (hj : m % p = j.1) : e ⟨m, hm⟩ = c j := by
  have hdiv : p * (m / p) + j.1 = m := by rw [← hj]; exact Nat.div_add_mod m p
  exact (congrArg e (Fin.ext hdiv.symm)).trans (hc (m / p) j (by omega))

end FiniteWords

/-! ### 2. Word Symmetry and Pattern Predicates -/

section WordPredicates
variable {α : Type*}

/-- An `n`-letter word `a : Fin n → α` is uniform if all of its entries are equal. -/
def IsUniformWord {n : ℕ} (a : Fin n → α) : Prop := ∀ i j : Fin n, a i = a j
lemma isUniformWord_def {n : ℕ} (a : Fin n → α) :
    IsUniformWord a = ∀ i j : Fin n, a i = a j := rfl
@[grind =] theorem isUniformWord_iff {n : ℕ} {a : Fin n → α} :
    IsUniformWord a ↔ ∀ i j : Fin n, a i = a j := .rfl
@[simp] theorem isUniformWord_const {n : ℕ} (c : α) :
    IsUniformWord (fun _ : Fin n ↦ c) := fun _ _ ↦ rfl

/-- Every word of length at most `1` is uniform. -/
theorem isUniformWord_of_le_one {n : ℕ} (hn : n ≤ 1) (a : Fin n → α) : IsUniformWord a := by
  intro i j; congr 1; ext; omega

/-- For `1 ≤ n`, `a` is uniform if and only if `a` is a constant function. -/
theorem isUniformWord_iff_exists_const {n : ℕ} (hn : 1 ≤ n) {a : Fin n → α} :
    IsUniformWord a ↔ ∃ c : α, a = fun _ ↦ c :=
  ⟨fun h ↦ ⟨a ⟨0, hn⟩, funext fun i ↦ h i ⟨0, hn⟩⟩, by rintro ⟨c, rfl⟩; exact isUniformWord_const c⟩

@[simp] theorem isUniformWord_reverseWord_iff {n : ℕ} {a : Fin n → α} :
    IsUniformWord (reverseWord a) ↔ IsUniformWord a :=
  ⟨fun h i j ↦ by simpa using h i.rev j.rev, fun h i j ↦ h i.rev j.rev⟩
/-- Reversing a uniform word yields a uniform word. -/
theorem IsUniformWord.reverseWord {n : ℕ} {a : Fin n → α} (h : IsUniformWord a) :
    IsUniformWord (reverseWord a) := isUniformWord_reverseWord_iff.mpr h
@[simp] theorem isUniformWord_neg_iff [InvolutiveNeg α] {n : ℕ} {a : Fin n → α} :
    IsUniformWord (-a) ↔ IsUniformWord a :=
  ⟨fun h i j ↦ neg_injective (h i j), fun h i j ↦ congrArg Neg.neg (h i j)⟩
/-- Every prefix of a uniform word is uniform. -/
theorem IsUniformWord.wordPrefix {n : ℕ} {a : Fin n → α} (h : IsUniformWord a) :
    IsUniformWord (wordPrefix a) := fun i j ↦ h ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
/-- Every suffix of a uniform word is uniform. -/
theorem IsUniformWord.wordSuffix {n : ℕ} {a : Fin n → α} (h : IsUniformWord a) :
    IsUniformWord (wordSuffix a) := fun i j ↦ h ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩

/-- Decidability of `IsUniformWord` when `α` has decidable equality. -/
instance instDecidablePredIsUniformWord [DecidableEq α] {n : ℕ} :
    DecidablePred (IsUniformWord (α := α) (n := n)) :=
  fun a ↦ decidable_of_iff (∀ i j : Fin n, a i = a j) isUniformWord_iff.symm

/-- An `n`-letter word `a : Fin n → α` is alternating if its even-indexed entries equal a constant
`c₀`, its odd-indexed entries equal a constant `c₁`, and `a` is not uniform. -/
def IsAlternatingWord {n : ℕ} (a : Fin n → α) : Prop :=
  (∃ c₀ c₁ : α, ∀ i : Fin n, a i = if Even i.1 then c₀ else c₁) ∧ ¬ IsUniformWord a
lemma isAlternatingWord_def {n : ℕ} (a : Fin n → α) :
    IsAlternatingWord a =
      ((∃ c₀ c₁ : α, ∀ i : Fin n, a i = if Even i.1 then c₀ else c₁) ∧ ¬ IsUniformWord a) := rfl
@[grind =] theorem isAlternatingWord_iff {n : ℕ} {a : Fin n → α} :
    IsAlternatingWord a ↔
      (∃ c₀ c₁ : α, ∀ i : Fin n, a i = if Even i.1 then c₀ else c₁) ∧ ¬ IsUniformWord a := .rfl
/-- An alternating word is not uniform. -/
theorem IsAlternatingWord.not_isUniformWord {n : ℕ} {a : Fin n → α} (h : IsAlternatingWord a) :
    ¬ IsUniformWord a := h.2

/-- Index-split characterization of `IsAlternatingWord` by `a_{2i} = c₀`, `a_{2i+1} = c₁`, and
non-uniformity. -/
theorem isAlternatingWord_iff_even_odd {n : ℕ} {a : Fin n → α} :
    IsAlternatingWord a ↔
      (∃ c₀ c₁ : α,
        (∀ (i : ℕ) (hi : 2 * i < n), a ⟨2 * i, hi⟩ = c₀) ∧
          (∀ (i : ℕ) (hi : 2 * i + 1 < n), a ⟨2 * i + 1, hi⟩ = c₁)) ∧
        ¬ IsUniformWord a := by
  refine and_congr_left fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c₀, c₁, ha⟩
    refine ⟨c₀, c₁, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hev : Even (2 * i) := ⟨i, by omega⟩
      simpa [hev] using ha ⟨2 * i, hi⟩
    · have hod : ¬ Even (2 * i + 1) := by rintro ⟨m, hm⟩; omega
      simpa [hod] using ha ⟨2 * i + 1, hi⟩
  · rintro ⟨c₀, c₁, heven, hodd⟩
    refine ⟨c₀, c₁, fun ⟨j, hj⟩ ↦ ?_⟩
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · have hev : Even (2 * i) := ⟨i, by omega⟩
      simpa [hev] using heven i hj
    · have hod : ¬ Even (2 * i + 1) := by rintro ⟨m, hm⟩; omega
      simpa [hod] using hodd i hj

/-- No word of length at most `1` is alternating. -/
theorem not_isAlternatingWord_of_le_one {n : ℕ} (hn : n ≤ 1) (a : Fin n → α) :
    ¬ IsAlternatingWord a := fun h ↦ h.2 (isUniformWord_of_le_one hn a)

/-- For `2 ≤ n`, `a` is alternating if and only if `a 0 ≠ a 1` and `a` alternates between `a 0` and
`a 1`. -/
theorem isAlternatingWord_iff_of_two_le {n : ℕ} (hn : 2 ≤ n) {a : Fin n → α} :
    IsAlternatingWord a ↔
      a ⟨0, by omega⟩ ≠ a ⟨1, by omega⟩ ∧
        ∀ i : Fin n, a i = if Even i.1 then a ⟨0, by omega⟩ else a ⟨1, by omega⟩ := by
  constructor
  · rintro ⟨⟨c₀, c₁, ha⟩, hnu⟩
    have h0 : a ⟨0, by omega⟩ = c₀ := by simpa using ha ⟨0, by omega⟩
    have h1 : a ⟨1, by omega⟩ = c₁ := by simpa using ha ⟨1, by omega⟩
    refine ⟨fun heq ↦ hnu fun i j ↦ ?_, fun i ↦ by rw [h0, h1]; exact ha i⟩
    have hc : c₀ = c₁ := h0.symm.trans (heq.trans h1)
    rw [ha i, ha j, hc]; split_ifs <;> rfl
  · rintro ⟨hne, ha⟩
    exact ⟨⟨a ⟨0, by omega⟩, a ⟨1, by omega⟩, ha⟩, fun hu ↦ hne (hu _ _)⟩

@[simp] theorem isAlternatingWord_reverseWord_iff {n : ℕ} {a : Fin n → α} :
    IsAlternatingWord (reverseWord a) ↔ IsAlternatingWord a := by
  suffices ∀ {u : Fin n → α}, IsAlternatingWord u → IsAlternatingWord (reverseWord u) from
    ⟨fun h ↦ reverseWord_reverseWord a ▸ this h, this⟩
  rintro u ⟨⟨c₀, c₁, hu⟩, hnu⟩
  refine ⟨?_, mt isUniformWord_reverseWord_iff.mp hnu⟩
  rcases Nat.even_or_odd' (n - 1) with ⟨m, hm | hm⟩
  · refine ⟨c₀, c₁, fun ⟨i, hi⟩ ↦ ?_⟩
    rw [reverseWord_apply_mk, hu]
    have hpar : Even (n - 1 - i) ↔ Even i :=
      ⟨fun ⟨r, hr⟩ ↦ ⟨m - r, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨m - r, by omega⟩⟩
    simp [hpar]
  · refine ⟨c₁, c₀, fun ⟨i, hi⟩ ↦ ?_⟩
    rw [reverseWord_apply_mk, hu]
    have hpar : Even (n - 1 - i) ↔ ¬ Even i := by
      refine ⟨fun ⟨r, hr⟩ ⟨s, hs⟩ ↦ by omega, fun hni ↦ ?_⟩
      rcases Nat.even_or_odd' i with ⟨s, hs | hs⟩
      · exact (hni ⟨s, by omega⟩).elim
      · exact ⟨m - s, by omega⟩
    by_cases hi_ev : Even i <;> simp [hpar, hi_ev]

/-- Decidability of `IsAlternatingWord` when `α` has decidable equality. -/
instance instDecidablePredIsAlternatingWord [DecidableEq α] {n : ℕ} :
    DecidablePred (IsAlternatingWord (α := α) (n := n)) :=
  fun a ↦
    if hn : 2 ≤ n then decidable_of_iff _ (isAlternatingWord_iff_of_two_le hn).symm
    else isFalse (not_isAlternatingWord_of_le_one (by omega) a)

/-- An `n`-letter word `a : Fin n → α` is symmetric (a palindrome) if `a i = a i.rev` for all `i`.
-/
def IsSymmetricWord {n : ℕ} (a : Fin n → α) : Prop := ∀ i : Fin n, a i = a i.rev
lemma isSymmetricWord_def {n : ℕ} (a : Fin n → α) :
    IsSymmetricWord a = ∀ i : Fin n, a i = a i.rev := rfl
@[grind =] theorem isSymmetricWord_iff {n : ℕ} {a : Fin n → α} :
    IsSymmetricWord a ↔ ∀ i : Fin n, a i = a i.rev := .rfl

/-- `a` is symmetric if and only if `reverseWord a = a`. -/
theorem isSymmetricWord_iff_reverseWord_eq {n : ℕ} {a : Fin n → α} :
    IsSymmetricWord a ↔ reverseWord a = a :=
  ⟨fun h ↦ funext fun i ↦ (h i).symm, fun h i ↦ (congrFun h i).symm⟩

/-- Index characterization of `IsSymmetricWord`: `a_i = a_{n - 1 - i}` for all `0 ≤ i < n`. -/
theorem isSymmetricWord_iff_index {n : ℕ} {a : Fin n → α} :
    IsSymmetricWord a ↔ ∀ (i : ℕ) (hi : i < n), a ⟨i, hi⟩ = a ⟨n - 1 - i, by omega⟩ := by
  rw [isSymmetricWord_iff_reverseWord_eq]
  refine ⟨fun h i hi ↦ by rw [← reverseWord_apply_mk a i hi, h],
    fun h ↦ funext fun ⟨i, hi⟩ ↦ by rw [reverseWord_apply_mk, ← h i hi]⟩

/-- Every uniform word is symmetric. -/
theorem IsUniformWord.isSymmetricWord {n : ℕ} {a : Fin n → α} (h : IsUniformWord a) :
    IsSymmetricWord a := fun i ↦ h i i.rev
@[simp] theorem isSymmetricWord_reverseWord_iff {n : ℕ} {a : Fin n → α} :
    IsSymmetricWord (reverseWord a) ↔ IsSymmetricWord a := by
  simp [isSymmetricWord_iff_reverseWord_eq, eq_comm]
@[simp] theorem isSymmetricWord_neg_iff [InvolutiveNeg α] {n : ℕ} {a : Fin n → α} :
    IsSymmetricWord (-a) ↔ IsSymmetricWord a :=
  ⟨fun h i ↦ neg_injective (h i), fun h i ↦ congrArg Neg.neg (h i)⟩

/-- Decidability of `IsSymmetricWord` when `α` has decidable equality. -/
instance instDecidablePredIsSymmetricWord [DecidableEq α] {n : ℕ} :
    DecidablePred (IsSymmetricWord (α := α) (n := n)) :=
  fun a ↦ decidable_of_iff (∀ i : Fin n, a i = a i.rev) isSymmetricWord_iff.symm

/-- An `n`-letter word `a : Fin n → α` is asymmetric if it is not symmetric. -/
def IsAsymmetricWord {n : ℕ} (a : Fin n → α) : Prop := ¬ IsSymmetricWord a
lemma isAsymmetricWord_def {n : ℕ} (a : Fin n → α) :
    IsAsymmetricWord a = ¬ IsSymmetricWord a := rfl
@[grind =] theorem isAsymmetricWord_iff {n : ℕ} {a : Fin n → α} :
    IsAsymmetricWord a ↔ ¬ IsSymmetricWord a := .rfl
/-- `a` is asymmetric if and only if `reverseWord a ≠ a`. -/
theorem isAsymmetricWord_iff_reverseWord_ne {n : ℕ} {a : Fin n → α} :
    IsAsymmetricWord a ↔ reverseWord a ≠ a := not_congr isSymmetricWord_iff_reverseWord_eq
@[simp] theorem not_isAsymmetricWord_iff {n : ℕ} {a : Fin n → α} :
    ¬ IsAsymmetricWord a ↔ IsSymmetricWord a := not_not
@[simp] theorem isAsymmetricWord_reverseWord_iff {n : ℕ} {a : Fin n → α} :
    IsAsymmetricWord (reverseWord a) ↔ IsAsymmetricWord a :=
  not_congr isSymmetricWord_reverseWord_iff
@[simp] theorem isAsymmetricWord_neg_iff [InvolutiveNeg α] {n : ℕ} {a : Fin n → α} :
    IsAsymmetricWord (-a) ↔ IsAsymmetricWord a := not_congr isSymmetricWord_neg_iff

/-- Decidability of `IsAsymmetricWord` when `α` has decidable equality. -/
instance instDecidablePredIsAsymmetricWord [DecidableEq α] {n : ℕ} :
    DecidablePred (IsAsymmetricWord (α := α) (n := n)) :=
  fun a ↦ decidable_of_iff (¬ IsSymmetricWord a) isAsymmetricWord_iff.symm

/-- An `n`-letter word `a : Fin n → α` is left-semi-symmetric if its length-`(n - 1)` prefix
`(a_0, ..., a_{n-2})` is symmetric. -/
def IsLeftSemiSymmetric {n : ℕ} (a : Fin n → α) : Prop := IsSymmetricWord (wordPrefix a)
lemma isLeftSemiSymmetric_def {n : ℕ} (a : Fin n → α) :
    IsLeftSemiSymmetric a = IsSymmetricWord (wordPrefix a) := rfl
@[grind =] theorem isLeftSemiSymmetric_iff {n : ℕ} {a : Fin n → α} :
    IsLeftSemiSymmetric a ↔ IsSymmetricWord (wordPrefix a) := .rfl

/-- Index characterization of `IsLeftSemiSymmetric`: `a_i = a_{n - 2 - i}` for all `i + 1 < n`. -/
theorem isLeftSemiSymmetric_iff_index {n : ℕ} {a : Fin n → α} :
    IsLeftSemiSymmetric a ↔
      ∀ (i : ℕ) (hi : i + 1 < n), a ⟨i, by omega⟩ = a ⟨n - 2 - i, by omega⟩ := by
  rw [isLeftSemiSymmetric_iff, isSymmetricWord_iff_index]
  exact ⟨fun h i hi ↦ by simpa [show n - 1 - 1 - i = n - 2 - i by omega] using h i (by omega),
    fun h i hi ↦ by simpa [show n - 1 - 1 - i = n - 2 - i by omega] using h i (by omega)⟩

/-- Every uniform word is left-semi-symmetric. -/
theorem IsUniformWord.isLeftSemiSymmetric {n : ℕ} {a : Fin n → α} (h : IsUniformWord a) :
    IsLeftSemiSymmetric a := h.wordPrefix.isSymmetricWord
@[simp] theorem isLeftSemiSymmetric_snocWord {n : ℕ} (x : Fin (n - 1) → α) (t : α) :
    IsLeftSemiSymmetric (snocWord x t) ↔ IsSymmetricWord x := by simp [isLeftSemiSymmetric_iff]

/-- Decidability of `IsLeftSemiSymmetric` when `α` has decidable equality. -/
instance instDecidablePredIsLeftSemiSymmetric [DecidableEq α] {n : ℕ} :
    DecidablePred (IsLeftSemiSymmetric (α := α) (n := n)) :=
  fun a ↦ decidable_of_iff (IsSymmetricWord (wordPrefix a)) isLeftSemiSymmetric_iff.symm

/-- An `n`-letter word `a : Fin n → α` is right-semi-symmetric if its length-`(n - 1)` suffix
`(a_1, ..., a_{n-1})` is symmetric. -/
def IsRightSemiSymmetric {n : ℕ} (a : Fin n → α) : Prop := IsSymmetricWord (wordSuffix a)
lemma isRightSemiSymmetric_def {n : ℕ} (a : Fin n → α) :
    IsRightSemiSymmetric a = IsSymmetricWord (wordSuffix a) := rfl
@[grind =] theorem isRightSemiSymmetric_iff {n : ℕ} {a : Fin n → α} :
    IsRightSemiSymmetric a ↔ IsSymmetricWord (wordSuffix a) := .rfl

/-- Index characterization of `IsRightSemiSymmetric`: `a_i = a_{n - i}` for all `1 ≤ i < n`. -/
theorem isRightSemiSymmetric_iff_index {n : ℕ} {a : Fin n → α} :
    IsRightSemiSymmetric a ↔
      ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < n), a ⟨i, hi2⟩ = a ⟨n - i, by omega⟩ := by
  rw [isRightSemiSymmetric_iff, isSymmetricWord_iff_index]
  refine ⟨fun h i hi1 hi2 ↦ ?_, fun h j hj ↦ ?_⟩
  · have hj := h (i - 1) (by omega); simp only [wordSuffix_apply] at hj
    convert hj using 2 <;> (ext; dsimp; omega)
  · have hi := h (j + 1) (by omega) (by omega); simp only [wordSuffix_apply]
    convert hi using 2; ext; dsimp; omega

/-- Every uniform word is right-semi-symmetric. -/
theorem IsUniformWord.isRightSemiSymmetric {n : ℕ} {a : Fin n → α} (h : IsUniformWord a) :
    IsRightSemiSymmetric a := h.wordSuffix.isSymmetricWord
@[simp] theorem isRightSemiSymmetric_consWord {n : ℕ} (s : α) (y : Fin (n - 1) → α) :
    IsRightSemiSymmetric (consWord s y) ↔ IsSymmetricWord y := by simp [isRightSemiSymmetric_iff]
@[simp] theorem isLeftSemiSymmetric_reverseWord_iff {n : ℕ} {a : Fin n → α} :
    IsLeftSemiSymmetric (reverseWord a) ↔ IsRightSemiSymmetric a := by
  simp [isLeftSemiSymmetric_iff, isRightSemiSymmetric_iff]
@[simp] theorem isRightSemiSymmetric_reverseWord_iff {n : ℕ} {a : Fin n → α} :
    IsRightSemiSymmetric (reverseWord a) ↔ IsLeftSemiSymmetric a := by
  simp [isLeftSemiSymmetric_iff, isRightSemiSymmetric_iff]

/-- Decidability of `IsRightSemiSymmetric` when `α` has decidable equality. -/
instance instDecidablePredIsRightSemiSymmetric [DecidableEq α] {n : ℕ} :
    DecidablePred (IsRightSemiSymmetric (α := α) (n := n)) :=
  fun a ↦ decidable_of_iff (IsSymmetricWord (wordSuffix a)) isRightSemiSymmetric_iff.symm

end WordPredicates

end Papers.arxiv_2507_02526
