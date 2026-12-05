module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Arndt and Carlitz Compositions", arXiv:2512.12354, https://arxiv.org/abs/2512.12354v1, DOI:
   https://doi.org/10.1016/j.tcs.2026.116156. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.WeakComposition

/-!
# Arndt--Carlitz, Lower/Upper Difference, and No-Adjacent-Ones Compositions

Formalizes the core composition families from Brian Hopkins and Aram Tangboonduangjit,
*"Arndt and Carlitz Compositions"* (`arXiv:2512.12354`, Sections 1–4):

- **Even-pair and adjacency list predicates**: `Papers.arxiv_2512_12354.PairwiseEvenRel`
  (constraining consecutive disjoint pairs `(l[2 * i], l[2 * i + 1])` while leaving a trailing
  odd-position element unconstrained), `ℕ`-native gap predicates
  `Papers.arxiv_2512_12354.diffGe` and `Papers.arxiv_2512_12354.diffLe`, and
  `Papers.arxiv_2512_12354.NoAdjOneList` (forbidding adjacent `1`s).
- **Composition families on `Composition n`**:
  - `Papers.arxiv_2512_12354.IsCarlitzArndt`, `Papers.arxiv_2512_12354.CarlitzArndt`,
    `Papers.arxiv_2512_12354.carlitzArndtFinset`, `Papers.arxiv_2512_12354.caCount`, and
    odd/even length splits (`Papers.arxiv_2512_12354.CarlitzArndtOdd`,
    `Papers.arxiv_2512_12354.CarlitzArndtEven`, `Papers.arxiv_2512_12354.caOddCount`,
    `Papers.arxiv_2512_12354.caEvenCount`).
  - `Papers.arxiv_2512_12354.IsNoAdjOne`, `Papers.arxiv_2512_12354.NoAdjOneComposition`,
    `Papers.arxiv_2512_12354.noAdjOneFinset`, `Papers.arxiv_2512_12354.noAdjOneCount`.
  - `Papers.arxiv_2512_12354.IsLowerCarlitzArndt`,
    `Papers.arxiv_2512_12354.LowerCarlitzArndt`,
    `Papers.arxiv_2512_12354.lowerCarlitzArndtFinset`,
    `Papers.arxiv_2512_12354.caLowerCount`, parity splits, and the Section 3 remark variant
    `Papers.arxiv_2512_12354.IsLowerCarlitzArndtLastGe` requiring odd-length compositions to have
    last part at least `k`.
  - `Papers.arxiv_2512_12354.IsUpperCarlitzArndt`,
    `Papers.arxiv_2512_12354.UpperCarlitzArndt`,
    `Papers.arxiv_2512_12354.upperCarlitzArndtFinset`,
    `Papers.arxiv_2512_12354.caUpperCount`, and parity splits.
  - Canonical equivalences to `(posCompositions n).filter (...)` via
    `Papers.arxiv_2512_12354.compositionEquivPosCompositions`, enabling computable cardinality
    reductions.

## Main declarations

- `Papers.arxiv_2512_12354.PairwiseEvenRel`, `Papers.arxiv_2512_12354.diffGe`,
  `Papers.arxiv_2512_12354.diffLe`, `Papers.arxiv_2512_12354.NoAdjOneList`: list and gap
  predicates with decidability and structural lemmas.
- `Papers.arxiv_2512_12354.IsCarlitzArndt`, `Papers.arxiv_2512_12354.CarlitzArndt`,
  `Papers.arxiv_2512_12354.caCount`, `Papers.arxiv_2512_12354.carlitzArndtEquivOddSumEven`,
  `Papers.arxiv_2512_12354.caCount_eq_odd_add_even`.
- `Papers.arxiv_2512_12354.IsNoAdjOne`, `Papers.arxiv_2512_12354.NoAdjOneComposition`,
  `Papers.arxiv_2512_12354.noAdjOneCount`.
- `Papers.arxiv_2512_12354.IsLowerCarlitzArndt`, `Papers.arxiv_2512_12354.LowerCarlitzArndt`,
  `Papers.arxiv_2512_12354.caLowerCount`, `Papers.arxiv_2512_12354.IsLowerCarlitzArndtLastGe`,
  `Papers.arxiv_2512_12354.caLowerLastGeCount`,
  `Papers.arxiv_2512_12354.caLowerLastGeEvenCount_eq_caLowerEvenCount`.
- `Papers.arxiv_2512_12354.IsUpperCarlitzArndt`, `Papers.arxiv_2512_12354.UpperCarlitzArndt`,
  `Papers.arxiv_2512_12354.caUpperCount`,
  `Papers.arxiv_2512_12354.caUpperCount_eq_odd_add_even`.

## Source correspondence

Source file: `ArndtCarlitz.tex` (`arXiv:2512.12354`):

- Section 2: `Papers.arxiv_2512_12354.IsCarlitzArndt`,
  `Papers.arxiv_2512_12354.CarlitzArndt`, `Papers.arxiv_2512_12354.carlitzArndtFinset`,
  `Papers.arxiv_2512_12354.caCount`, `Papers.arxiv_2512_12354.CarlitzArndtOdd`,
  `Papers.arxiv_2512_12354.CarlitzArndtEven`.
- Section 2 (`\label{tabno11}` setup): `Papers.arxiv_2512_12354.NoAdjOneList`,
  `Papers.arxiv_2512_12354.IsNoAdjOne`, `Papers.arxiv_2512_12354.NoAdjOneComposition`,
  `Papers.arxiv_2512_12354.noAdjOneFinset`, `Papers.arxiv_2512_12354.noAdjOneCount`.
- Section 3 (`\label{calowerdef}`, Section 3 closing Remark):
  `Papers.arxiv_2512_12354.IsLowerCarlitzArndt`, `Papers.arxiv_2512_12354.LowerCarlitzArndt`,
  `Papers.arxiv_2512_12354.caLowerCount`, `Papers.arxiv_2512_12354.IsLowerCarlitzArndtLastGe`,
  `Papers.arxiv_2512_12354.caLowerLastGeEvenCount_eq_caLowerEvenCount`.
- Section 4: `Papers.arxiv_2512_12354.IsUpperCarlitzArndt`,
  `Papers.arxiv_2512_12354.UpperCarlitzArndt`, `Papers.arxiv_2512_12354.caUpperCount`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_12354

open scoped Finset
open Combinatorics

/-! ### Even-pair and adjacency list predicates -/

/-- Pairwise relation holding on consecutive disjoint pairs `(l[2 * i], l[2 * i + 1])` of a
list `l`, leaving the final element unconstrained when `l.length` is odd. -/
def PairwiseEvenRel {α : Type*} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => R a b ∧ PairwiseEvenRel R t

theorem pairwiseEvenRel_def {α : Type*} (R : α → α → Prop) (l : List α) :
    PairwiseEvenRel R l ↔
      match l with
      | [] => True
      | [_] => True
      | a :: b :: t => R a b ∧ PairwiseEvenRel R t := by
  cases l with
  | nil => rfl
  | cons a t => cases t <;> rfl

@[simp] theorem pairwiseEvenRel_nil {α : Type*} (R : α → α → Prop) :
    PairwiseEvenRel R [] := trivial

@[simp] theorem pairwiseEvenRel_singleton {α : Type*} (R : α → α → Prop) (a : α) :
    PairwiseEvenRel R [a] := trivial

@[simp, grind =] theorem pairwiseEvenRel_cons_cons {α : Type*} (R : α → α → Prop)
    (a b : α) (t : List α) :
    PairwiseEvenRel R (a :: b :: t) ↔ R a b ∧ PairwiseEvenRel R t := Iff.rfl

/-- Decidability of `PairwiseEvenRel R` when `R` is decidable. -/
instance instDecidablePairwiseEvenRel {α : Type*} (R : α → α → Prop) [DecidableRel R] :
    ∀ l : List α, Decidable (PairwiseEvenRel R l)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | a :: b :: t =>
    let _ := instDecidablePairwiseEvenRel R t
    inferInstanceAs (Decidable (R a b ∧ PairwiseEvenRel R t))

/-- Monotonicity of `PairwiseEvenRel` with respect to the underlying binary relation. -/
theorem PairwiseEvenRel.mono {α : Type*} {R S : α → α → Prop}
    (hRS : ∀ {a b}, R a b → S a b) : ∀ {l : List α}, PairwiseEvenRel R l → PairwiseEvenRel S l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨hab, ht⟩ => ⟨hRS hab, PairwiseEvenRel.mono hRS ht⟩

/-- Universal relation validity for `PairwiseEvenRel`. -/
theorem PairwiseEvenRel.of_rel {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b) :
    ∀ l : List α, PairwiseEvenRel R l
  | [] => trivial
  | [_] => trivial
  | a :: b :: t => ⟨hR a b, PairwiseEvenRel.of_rel hR t⟩

/-- Index characterization of `PairwiseEvenRel R l`. -/
theorem PairwiseEvenRel.iff_forall_index {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α},
      PairwiseEvenRel R l ↔ ∀ i : ℕ, (h : 2 * i + 1 < l.length) → R l[2 * i] l[2 * i + 1]
  | [] => ⟨fun _ _ h ↦ by simp at h, fun _ ↦ trivial⟩
  | [_] => ⟨fun _ _ h ↦ by simp at h, fun _ ↦ trivial⟩
  | _ :: _ :: t => by
    have ih := PairwiseEvenRel.iff_forall_index (R := R) (l := t)
    refine ⟨fun ⟨hab, ht⟩ i hi ↦ ?_, fun hf ↦ ⟨hf 0 (by simp), ih.mpr fun j hj ↦ ?_⟩⟩
    · cases i with
      | zero => exact hab
      | succ j =>
        simp only [List.length_cons] at hi
        simpa [Nat.mul_add, add_assoc] using ih.mp ht j (by omega)
    · simpa [Nat.mul_add, add_assoc] using hf (j + 1) (by simp only [List.length_cons]; omega)

/-- If `l₁` has even length, `PairwiseEvenRel R (l₁ ++ l₂)` splits across `l₁` and `l₂`. -/
theorem pairwiseEvenRel_append_of_even {α : Type*} {R : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, l₁.length % 2 = 0 →
      (PairwiseEvenRel R (l₁ ++ l₂) ↔ PairwiseEvenRel R l₁ ∧ PairwiseEvenRel R l₂)
  | [], _, _ => by simp
  | [_], _, h => by simp at h
  | a :: b :: t, l₂, h => by
    simp only [List.length_cons] at h
    have ih := pairwiseEvenRel_append_of_even (R := R) (l₁ := t) (l₂ := l₂) (by omega)
    simp only [List.cons_append, pairwiseEvenRel_cons_cons, ih, and_assoc]

/-- Appending a single element to an even-length list preserves `PairwiseEvenRel`. -/
theorem pairwiseEvenRel_concat_of_even {α : Type*} {R : α → α → Prop} {l : List α}
    (heven : l.length % 2 = 0) (a : α) :
    PairwiseEvenRel R (l.concat a) ↔ PairwiseEvenRel R l := by
  rw [List.concat_eq_append, pairwiseEvenRel_append_of_even heven]
  simp

/-- Dropping the unconstrained last element of an odd-length list preserves `PairwiseEvenRel`. -/
theorem pairwiseEvenRel_dropLast_of_odd {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.length % 2 = 1 → (PairwiseEvenRel R l ↔ PairwiseEvenRel R l.dropLast)
  | [], h => by simp at h
  | [a], _ => by simp
  | [_, _], h => by simp at h
  | a :: b :: c :: t, h => by
    simp only [List.length_cons] at h
    have ih := pairwiseEvenRel_dropLast_of_odd (R := R) (l := c :: t) (by
      simp only [List.length_cons]; omega)
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), pairwiseEvenRel_cons_cons, ih]

/-- Dropping the last two elements of any list preserves `PairwiseEvenRel`. -/
theorem PairwiseEvenRel.dropLast_dropLast {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, PairwiseEvenRel R l → PairwiseEvenRel R l.dropLast.dropLast
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | [_, _, _], _ => trivial
  | _ :: _ :: c :: d :: t, ⟨hab, hcd⟩ => by
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), pairwiseEvenRel_cons_cons]
    exact ⟨hab, PairwiseEvenRel.dropLast_dropLast hcd⟩

private theorem eq_dropLast_dropLast_append_of_length_ge_two {α : Type*} :
    ∀ {l : List α} (hle : 2 ≤ l.length),
      l = l.dropLast.dropLast ++ [l[l.length - 2]'(by omega), l[l.length - 1]'(by omega)]
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], _ => by simp
  | a :: b :: c :: t, _ => by
    have ih := eq_dropLast_dropLast_append_of_length_ge_two (l := b :: c :: t) (by simp)
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.length_cons] at ih ⊢
    conv_lhs => rw [ih]
    rfl

/-- Characterization of `PairwiseEvenRel` on a nonempty even-length list by `l.dropLast.dropLast`
and its final pair `(l[l.length - 2], l[l.length - 1])`. -/
theorem pairwiseEvenRel_dropLast_dropLast_of_even {α : Type*} {R : α → α → Prop} {l : List α}
    (heven : l.length % 2 = 0) (hle : 2 ≤ l.length) :
    PairwiseEvenRel R l ↔
      PairwiseEvenRel R l.dropLast.dropLast ∧ R l[l.length - 2] l[l.length - 1] := by
  have heven' : l.dropLast.dropLast.length % 2 = 0 := by simp only [List.length_dropLast]; omega
  conv_lhs => rw [eq_dropLast_dropLast_append_of_length_ge_two hle]
  simp [pairwiseEvenRel_append_of_even heven']

/-- Pulling `PairwiseEvenRel` back along `List.map f`. -/
theorem pairwiseEvenRel_map {α β : Type*} (f : α → β) (R : β → β → Prop) :
    ∀ l : List α, PairwiseEvenRel R (l.map f) ↔ PairwiseEvenRel (fun a b ↦ R (f a) (f b)) l
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | _ :: _ :: t => by
    simp only [List.map_cons, pairwiseEvenRel_cons_cons, pairwiseEvenRel_map f R t]

/-- Dropping the first two elements preserves `PairwiseEvenRel`. -/
theorem PairwiseEvenRel.drop_two {α : Type*} {R : α → α → Prop} {l : List α}
    (hl : PairwiseEvenRel R l) : PairwiseEvenRel R (l.drop 2) := by
  rcases l with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all

/-- Dropping an even prefix preserves `PairwiseEvenRel`. -/
theorem PairwiseEvenRel.drop_of_even {α : Type*} {R : α → α → Prop} :
    ∀ {k : ℕ} {l : List α}, k % 2 = 0 → PairwiseEvenRel R l → PairwiseEvenRel R (l.drop k)
  | 0, _, _, hl => by simpa using hl
  | 1, _, hk, _ => by simp at hk
  | k + 2, l, hk, hl => by
    rw [add_comm, ← List.drop_drop]
    exact PairwiseEvenRel.drop_of_even (by omega) hl.drop_two

/-- Reversing an even-length list preserves `PairwiseEvenRel` when `R` is symmetric. -/
theorem pairwiseEvenRel_reverse_of_even {α : Type*} {R : α → α → Prop}
    (hR : ∀ {a b}, R a b → R b a) :
    ∀ {l : List α}, l.length % 2 = 0 → (PairwiseEvenRel R l.reverse ↔ PairwiseEvenRel R l)
  | [], _ => by simp
  | [_], h => by simp at h
  | a :: b :: t, h => by
    simp only [List.length_cons] at h
    have ht : t.length % 2 = 0 := by omega
    have htrev : t.reverse.length % 2 = 0 := by simpa using ht
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc,
      pairwiseEvenRel_append_of_even htrev, pairwiseEvenRel_reverse_of_even hR ht]
    simp only [List.cons_append, List.nil_append, pairwiseEvenRel_cons_cons, pairwiseEvenRel_nil,
      and_true]
    exact ⟨fun ⟨ht', hba⟩ ↦ ⟨hR hba, ht'⟩, fun ⟨hab, ht'⟩ ↦ ⟨ht', hR hab⟩⟩

/-- `ℕ`-native predicate expressing `|a - b| ≥ k` without truncated subtraction. -/
def diffGe (k a b : ℕ) : Prop := a + k ≤ b ∨ b + k ≤ a

theorem diffGe_def (k a b : ℕ) : diffGe k a b ↔ a + k ≤ b ∨ b + k ≤ a := Iff.rfl

/-- Decidability of `Papers.arxiv_2512_12354.diffGe`. -/
instance instDecidableDiffGe (k a b : ℕ) : Decidable (diffGe k a b) :=
  inferInstanceAs (Decidable (a + k ≤ b ∨ b + k ≤ a))

@[simp] theorem diffGe_zero (a b : ℕ) : diffGe 0 a b := by rw [diffGe_def]; omega
@[simp, grind =] theorem diffGe_self (k a : ℕ) : diffGe k a a ↔ k = 0 := by rw [diffGe_def]; omega
@[simp, grind =] theorem diffGe_one_iff (a b : ℕ) : diffGe 1 a b ↔ a ≠ b := by
  rw [diffGe_def]; omega

theorem diffGe_comm (k a b : ℕ) : diffGe k a b ↔ diffGe k b a := or_comm

/-- Equivalent integer absolute-value formulation `k ≤ |(a : ℤ) - b|` of
`Papers.arxiv_2512_12354.diffGe`. -/
theorem diffGe_iff_natAbs (k a b : ℕ) : diffGe k a b ↔ k ≤ ((a : ℤ) - b).natAbs := by
  rw [diffGe_def]; omega

/-- Anti-monotonicity of `Papers.arxiv_2512_12354.diffGe` in the threshold `k`. -/
theorem diffGe_mono {k₁ k₂ a b : ℕ} (hk : k₁ ≤ k₂) (h : diffGe k₂ a b) : diffGe k₁ a b := by
  rw [diffGe_def] at h ⊢; omega

/-- `ℕ`-native predicate expressing `|a - b| ≤ k` without truncated subtraction. -/
def diffLe (k a b : ℕ) : Prop := a ≤ b + k ∧ b ≤ a + k

theorem diffLe_def (k a b : ℕ) : diffLe k a b ↔ a ≤ b + k ∧ b ≤ a + k := Iff.rfl

/-- Decidability of `Papers.arxiv_2512_12354.diffLe`. -/
instance instDecidableDiffLe (k a b : ℕ) : Decidable (diffLe k a b) :=
  inferInstanceAs (Decidable (a ≤ b + k ∧ b ≤ a + k))

@[simp] theorem diffLe_self (k a : ℕ) : diffLe k a a := by rw [diffLe_def]; omega
@[simp, grind =] theorem diffLe_zero_iff (a b : ℕ) : diffLe 0 a b ↔ a = b := by
  rw [diffLe_def]; omega

theorem diffLe_comm (k a b : ℕ) : diffLe k a b ↔ diffLe k b a := and_comm

/-- Equivalent integer absolute-value formulation `|(a : ℤ) - b| ≤ k` of
`Papers.arxiv_2512_12354.diffLe`. -/
theorem diffLe_iff_natAbs (k a b : ℕ) : diffLe k a b ↔ ((a : ℤ) - b).natAbs ≤ k := by
  rw [diffLe_def]; omega

/-- Monotonicity of `Papers.arxiv_2512_12354.diffLe` in the threshold `k`. -/
theorem diffLe_mono {k₁ k₂ a b : ℕ} (hk : k₁ ≤ k₂) (h : diffLe k₁ a b) : diffLe k₂ a b := by
  rw [diffLe_def] at h ⊢; omega

theorem not_diffLe_iff (k a b : ℕ) : ¬diffLe k a b ↔ b + k < a ∨ a + k < b := by
  rw [diffLe_def]; omega

/-- List predicate forbidding adjacent occurrences of `(1, 1)` anywhere in a list. -/
def NoAdjOneList : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => ¬(a = 1 ∧ b = 1) ∧ NoAdjOneList (b :: t)

theorem noAdjOneList_def (l : List ℕ) :
    NoAdjOneList l ↔
      match l with
      | [] => True
      | [_] => True
      | a :: b :: t => ¬(a = 1 ∧ b = 1) ∧ NoAdjOneList (b :: t) := by
  cases l with
  | nil => rfl
  | cons a t => cases t <;> rfl

@[simp] theorem noAdjOneList_nil : NoAdjOneList [] := trivial
@[simp] theorem noAdjOneList_singleton (a : ℕ) : NoAdjOneList [a] := trivial
@[simp, grind =] theorem noAdjOneList_cons_cons (a b : ℕ) (t : List ℕ) :
    NoAdjOneList (a :: b :: t) ↔ ¬(a = 1 ∧ b = 1) ∧ NoAdjOneList (b :: t) := Iff.rfl

/-- Decidability of `Papers.arxiv_2512_12354.NoAdjOneList`. -/
instance instDecidableNoAdjOneList : ∀ l : List ℕ, Decidable (NoAdjOneList l)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | a :: b :: t =>
    let _ := instDecidableNoAdjOneList (b :: t)
    inferInstanceAs (Decidable (¬(a = 1 ∧ b = 1) ∧ NoAdjOneList (b :: t)))

/-- Index characterization of `Papers.arxiv_2512_12354.NoAdjOneList`. -/
theorem noAdjOneList_iff_forall_index :
    ∀ l : List ℕ, NoAdjOneList l ↔ ∀ i : ℕ, (h : i + 1 < l.length) → ¬(l[i] = 1 ∧ l[i + 1] = 1)
  | [] => ⟨fun _ _ h ↦ by simp at h, fun _ ↦ trivial⟩
  | [_] => ⟨fun _ _ h ↦ by simp at h, fun _ ↦ trivial⟩
  | _ :: b :: t => by
    have ih := noAdjOneList_iff_forall_index (b :: t)
    refine ⟨fun ⟨hab, ht⟩ i hi ↦ ?_, fun hf ↦ ⟨hf 0 (by simp), ih.mpr fun j hj ↦ ?_⟩⟩
    · cases i with
      | zero => exact hab
      | succ j =>
        simp only [List.length_cons] at hi
        exact ih.mp ht j (by simp only [List.length_cons]; omega)
    · exact hf (j + 1) (by simpa [List.length_cons] using Nat.succ_lt_succ hj)

/-- Characterization of `NoAdjOneList` on `l₁ ++ l₂` via `(l₁.getLast?, l₂.head?)`. -/
theorem noAdjOneList_append_iff :
    ∀ l₁ l₂ : List ℕ,
      NoAdjOneList (l₁ ++ l₂) ↔
        NoAdjOneList l₁ ∧ NoAdjOneList l₂ ∧
          ∀ a b, l₁.getLast? = some a → l₂.head? = some b → ¬(a = 1 ∧ b = 1)
  | [], l₂ => by simp
  | [x], [] => by simp
  | [x], b :: t => by simp [noAdjOneList_cons_cons, and_comm]
  | x :: y :: t₁, l₂ => by
    have ih := noAdjOneList_append_iff (y :: t₁) l₂
    conv_lhs =>
      rw [List.cons_append, List.cons_append, noAdjOneList_cons_cons, ← List.cons_append, ih]
    simp only [noAdjOneList_cons_cons, List.getLast?_cons_cons, and_assoc]

/-! ### Core composition families on `Composition n` -/

/-- Parity split of a decidable composition predicate into odd and even length subtypes. -/
def subtypeEquivOddSumEven {n : ℕ} (P : Composition n → Prop) :
    { c : Composition n // P c } ≃
      { c : { c : Composition n // P c } // c.1.length % 2 = 1 } ⊕
        { c : { c : Composition n // P c } // c.1.length % 2 = 0 } where
  toFun c :=
    if h : c.1.length % 2 = 1 then Sum.inl ⟨c, h⟩
    else Sum.inr ⟨c, by have := Nat.mod_two_eq_zero_or_one c.1.length; omega⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv c := by by_cases h : c.1.length % 2 = 1 <;> simp [h]
  right_inv x := by
    rcases x with ⟨c, hc⟩ | ⟨c, hc⟩
    · simp [hc]
    · have hne : c.1.length % 2 ≠ 1 := by omega
      simp [hne]

/-- Equivalence between a composition subtype and the corresponding filtered `posCompositions n`
subtype. -/
def subtypeEquivPosCompositionsFilter {n : ℕ}
    (P : Composition n → Prop) (Q : List ℕ → Prop) [DecidablePred Q]
    (hPQ : ∀ c : Composition n, P c ↔ Q c.blocks) :
    { c : Composition n // P c } ≃ { K : List ℕ // K ∈ (posCompositions n).filter Q } where
  toFun c := ⟨c.1.blocks, Finset.mem_filter.mpr
    ⟨(compositionEquivPosCompositions n c.1).2, (hPQ c.1).mp c.2⟩⟩
  invFun K :=
    let c := (compositionEquivPosCompositions n).symm ⟨K.1, (Finset.mem_filter.mp K.2).1⟩
    ⟨c, (hPQ c).mpr (Finset.mem_filter.mp K.2).2⟩
  left_inv _ := Subtype.ext (Composition.ext rfl)
  right_inv _ := Subtype.ext rfl

private theorem card_subtype_eq_card_posCompositions_filter {n : ℕ}
    (P : Composition n → Prop) [DecidablePred P] (Q : List ℕ → Prop) [DecidablePred Q]
    (hPQ : ∀ c : Composition n, P c ↔ Q c.blocks) :
    Fintype.card { c : Composition n // P c } = ((posCompositions n).filter Q).card := by
  rw [Fintype.card_congr (subtypeEquivPosCompositionsFilter P Q hPQ), Fintype.card_coe]

private theorem card_parity_subtype_eq_card_posCompositions_filter {n : ℕ}
    (P : Composition n → Prop) [DecidablePred P] (Q : List ℕ → Prop) [DecidablePred Q]
    (hPQ : ∀ c : Composition n, P c ↔ Q c.blocks) (r : ℕ) :
    Fintype.card { c : { c : Composition n // P c } // c.1.length % 2 = r } =
      ((posCompositions n).filter fun K ↦ Q K ∧ K.length % 2 = r).card := by
  let e :
      { c : { c : Composition n // P c } // c.1.length % 2 = r } ≃
        { K : List ℕ // K ∈ (posCompositions n).filter fun K ↦ Q K ∧ K.length % 2 = r } :=
    { toFun c := ⟨c.1.1.blocks, Finset.mem_filter.mpr
        ⟨(compositionEquivPosCompositions n c.1.1).2, (hPQ c.1.1).mp c.1.2, c.2⟩⟩
      invFun K :=
        let c := (compositionEquivPosCompositions n).symm ⟨K.1, (Finset.mem_filter.mp K.2).1⟩
        ⟨⟨c, (hPQ c).mpr (Finset.mem_filter.mp K.2).2.1⟩, (Finset.mem_filter.mp K.2).2.2⟩
      left_inv _ := Subtype.ext (Subtype.ext (Composition.ext rfl))
      right_inv _ := Subtype.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]

/-! #### Carlitz--Arndt compositions -/

/-- A composition `c : Composition n` is Carlitz--Arndt (`CA(n)`) if `c_{2i-1} ≠ c_{2i}` for
every consecutive disjoint pair of parts, leaving the last part unrestricted if `c.length` is
odd. -/
def IsCarlitzArndt {n : ℕ} (c : Composition n) : Prop := PairwiseEvenRel (· ≠ ·) c.blocks

theorem isCarlitzArndt_def {n : ℕ} (c : Composition n) :
    IsCarlitzArndt c ↔ PairwiseEvenRel (· ≠ ·) c.blocks := Iff.rfl

@[simp, grind =] theorem isCarlitzArndt_iff {n : ℕ} {c : Composition n} :
    IsCarlitzArndt c ↔ PairwiseEvenRel (· ≠ ·) c.blocks := Iff.rfl

/-- Decidability of `Papers.arxiv_2512_12354.IsCarlitzArndt`. -/
instance instDecidablePredIsCarlitzArndt {n : ℕ} : DecidablePred (@IsCarlitzArndt n) :=
  fun c ↦ inferInstanceAs (Decidable (PairwiseEvenRel (· ≠ ·) c.blocks))

/-- The subtype of Carlitz--Arndt compositions of `n`. -/
abbrev CarlitzArndt (n : ℕ) := { c : Composition n // IsCarlitzArndt c }

/-- The finite set of Carlitz--Arndt compositions of `n`. -/
def carlitzArndtFinset (n : ℕ) : Finset (Composition n) := Finset.univ.filter IsCarlitzArndt

theorem carlitzArndtFinset_def (n : ℕ) :
    carlitzArndtFinset n = Finset.univ.filter IsCarlitzArndt := rfl

@[simp, grind =] theorem mem_carlitzArndtFinset_iff {n : ℕ} {c : Composition n} :
    c ∈ carlitzArndtFinset n ↔ IsCarlitzArndt c := by simp [carlitzArndtFinset]

/-- The number `ca(n)` of Carlitz--Arndt compositions of `n`. -/
def caCount (n : ℕ) : ℕ := Fintype.card (CarlitzArndt n)

theorem caCount_def (n : ℕ) : caCount n = Fintype.card (CarlitzArndt n) := rfl

theorem caCount_eq_card_finset (n : ℕ) : caCount n = (carlitzArndtFinset n).card := by
  rw [caCount_def, carlitzArndtFinset_def, Fintype.card_subtype]

/-- Odd-length Carlitz--Arndt compositions of `n`. -/
abbrev CarlitzArndtOdd (n : ℕ) := { c : CarlitzArndt n // c.1.length % 2 = 1 }

/-- Even-length Carlitz--Arndt compositions of `n`. -/
abbrev CarlitzArndtEven (n : ℕ) := { c : CarlitzArndt n // c.1.length % 2 = 0 }

/-- The number `ca^o(n)` of odd-length Carlitz--Arndt compositions of `n`. -/
def caOddCount (n : ℕ) : ℕ := Fintype.card (CarlitzArndtOdd n)

theorem caOddCount_def (n : ℕ) : caOddCount n = Fintype.card (CarlitzArndtOdd n) := rfl

/-- The number `ca^e(n)` of even-length Carlitz--Arndt compositions of `n`. -/
def caEvenCount (n : ℕ) : ℕ := Fintype.card (CarlitzArndtEven n)

theorem caEvenCount_def (n : ℕ) : caEvenCount n = Fintype.card (CarlitzArndtEven n) := rfl

/-- Parity decomposition `CA(n) ≃ CA^o(n) ⊕ CA^e(n)` of Carlitz--Arndt compositions. -/
def carlitzArndtEquivOddSumEven (n : ℕ) :
    CarlitzArndt n ≃ CarlitzArndtOdd n ⊕ CarlitzArndtEven n :=
  subtypeEquivOddSumEven IsCarlitzArndt

@[simp] theorem carlitzArndtEquivOddSumEven_symm_inl (n : ℕ) (c : CarlitzArndtOdd n) :
    (carlitzArndtEquivOddSumEven n).symm (Sum.inl c) = c.1 := rfl

@[simp] theorem carlitzArndtEquivOddSumEven_symm_inr (n : ℕ) (c : CarlitzArndtEven n) :
    (carlitzArndtEquivOddSumEven n).symm (Sum.inr c) = c.1 := rfl

/-- Parity count split `ca(n) = ca^o(n) + ca^e(n)`. -/
theorem caCount_eq_odd_add_even (n : ℕ) : caCount n = caOddCount n + caEvenCount n := by
  rw [caCount_def, caOddCount_def, caEvenCount_def,
    Fintype.card_congr (carlitzArndtEquivOddSumEven n), Fintype.card_sum]

/-- Bijection between `CarlitzArndt n` and `(posCompositions n).filter (PairwiseEvenRel (· ≠ ·))`.
-/
def carlitzArndtEquivPosCompositionsFilter (n : ℕ) :
    CarlitzArndt n ≃ { K : List ℕ // K ∈ (posCompositions n).filter (PairwiseEvenRel (· ≠ ·)) } :=
  subtypeEquivPosCompositionsFilter IsCarlitzArndt (PairwiseEvenRel (· ≠ ·)) fun _ ↦
    isCarlitzArndt_iff

@[simp] theorem carlitzArndtEquivPosCompositionsFilter_apply (n : ℕ) (c : CarlitzArndt n) :
    ((carlitzArndtEquivPosCompositionsFilter n c :
      { K : List ℕ // K ∈ (posCompositions n).filter (PairwiseEvenRel (· ≠ ·)) }) : List ℕ) =
      c.1.blocks := rfl

@[simp] theorem carlitzArndtEquivPosCompositionsFilter_symm_apply_blocks (n : ℕ)
    (K : { K : List ℕ // K ∈ (posCompositions n).filter (PairwiseEvenRel (· ≠ ·)) }) :
    ((carlitzArndtEquivPosCompositionsFilter n).symm K).1.blocks = K.1 := rfl

theorem caCount_eq_card_posCompositions_filter (n : ℕ) :
    caCount n = ((posCompositions n).filter (PairwiseEvenRel (· ≠ ·))).card :=
  card_subtype_eq_card_posCompositions_filter IsCarlitzArndt (PairwiseEvenRel (· ≠ ·)) fun _ ↦
    isCarlitzArndt_iff

theorem caOddCount_eq_card_posCompositions_filter (n : ℕ) :
    caOddCount n =
      ((posCompositions n).filter fun K ↦ PairwiseEvenRel (· ≠ ·) K ∧ K.length % 2 = 1).card :=
  card_parity_subtype_eq_card_posCompositions_filter IsCarlitzArndt (PairwiseEvenRel (· ≠ ·))
    (fun _ ↦ isCarlitzArndt_iff) 1

theorem caEvenCount_eq_card_posCompositions_filter (n : ℕ) :
    caEvenCount n =
      ((posCompositions n).filter fun K ↦ PairwiseEvenRel (· ≠ ·) K ∧ K.length % 2 = 0).card :=
  card_parity_subtype_eq_card_posCompositions_filter IsCarlitzArndt (PairwiseEvenRel (· ≠ ·))
    (fun _ ↦ isCarlitzArndt_iff) 0

/-! #### Compositions with no adjacent parts equal to `1` -/

/-- A composition `c : Composition n` lies in `C_{\widehat{1,1}}(n)` if it contains no consecutive
parts `(1, 1)`. -/
def IsNoAdjOne {n : ℕ} (c : Composition n) : Prop := NoAdjOneList c.blocks

theorem isNoAdjOne_def {n : ℕ} (c : Composition n) : IsNoAdjOne c ↔ NoAdjOneList c.blocks :=
  Iff.rfl

@[simp, grind =] theorem isNoAdjOne_iff {n : ℕ} {c : Composition n} :
    IsNoAdjOne c ↔ NoAdjOneList c.blocks := Iff.rfl

/-- Decidability of `Papers.arxiv_2512_12354.IsNoAdjOne`. -/
instance instDecidablePredIsNoAdjOne {n : ℕ} : DecidablePred (@IsNoAdjOne n) :=
  fun c ↦ inferInstanceAs (Decidable (NoAdjOneList c.blocks))

/-- The subtype of compositions of `n` without adjacent parts `1`. -/
abbrev NoAdjOneComposition (n : ℕ) := { c : Composition n // IsNoAdjOne c }

/-- The finite set of compositions of `n` without adjacent parts `1`. -/
def noAdjOneFinset (n : ℕ) : Finset (Composition n) := Finset.univ.filter IsNoAdjOne

theorem noAdjOneFinset_def (n : ℕ) : noAdjOneFinset n = Finset.univ.filter IsNoAdjOne := rfl

@[simp, grind =] theorem mem_noAdjOneFinset_iff {n : ℕ} {c : Composition n} :
    c ∈ noAdjOneFinset n ↔ IsNoAdjOne c := by simp [noAdjOneFinset]

/-- The number `c_{\widehat{1,1}}(n)` of compositions of `n` without adjacent parts `1`. -/
def noAdjOneCount (n : ℕ) : ℕ := Fintype.card (NoAdjOneComposition n)

theorem noAdjOneCount_def (n : ℕ) : noAdjOneCount n = Fintype.card (NoAdjOneComposition n) := rfl

theorem noAdjOneCount_eq_card_finset (n : ℕ) : noAdjOneCount n = (noAdjOneFinset n).card := by
  rw [noAdjOneCount_def, noAdjOneFinset_def, Fintype.card_subtype]

/-- Bijection between `NoAdjOneComposition n` and `(posCompositions n).filter NoAdjOneList`. -/
def noAdjOneEquivPosCompositionsFilter (n : ℕ) :
    NoAdjOneComposition n ≃ { K : List ℕ // K ∈ (posCompositions n).filter NoAdjOneList } :=
  subtypeEquivPosCompositionsFilter IsNoAdjOne NoAdjOneList fun _ ↦ isNoAdjOne_iff

@[simp] theorem noAdjOneEquivPosCompositionsFilter_apply (n : ℕ) (c : NoAdjOneComposition n) :
    ((noAdjOneEquivPosCompositionsFilter n c :
      { K : List ℕ // K ∈ (posCompositions n).filter NoAdjOneList }) : List ℕ) = c.1.blocks := rfl

@[simp] theorem noAdjOneEquivPosCompositionsFilter_symm_apply_blocks (n : ℕ)
    (K : { K : List ℕ // K ∈ (posCompositions n).filter NoAdjOneList }) :
    ((noAdjOneEquivPosCompositionsFilter n).symm K).1.blocks = K.1 := rfl

theorem noAdjOneCount_eq_card_posCompositions_filter (n : ℕ) :
    noAdjOneCount n = ((posCompositions n).filter NoAdjOneList).card :=
  card_subtype_eq_card_posCompositions_filter IsNoAdjOne NoAdjOneList fun _ ↦ isNoAdjOne_iff

/-! #### Lower-bounded generalized Carlitz--Arndt compositions -/

/-- A composition `c : Composition n` lies in `CA_{\ge k}(n)` if `|c_{2i-1} - c_{2i}| ≥ k` for
every consecutive disjoint pair of parts, leaving the last part unrestricted if `c.length` is
odd. -/
def IsLowerCarlitzArndt (k : ℕ) {n : ℕ} (c : Composition n) : Prop :=
  PairwiseEvenRel (diffGe k) c.blocks

theorem isLowerCarlitzArndt_def (k : ℕ) {n : ℕ} (c : Composition n) :
    IsLowerCarlitzArndt k c ↔ PairwiseEvenRel (diffGe k) c.blocks := Iff.rfl

@[simp, grind =] theorem isLowerCarlitzArndt_iff (k : ℕ) {n : ℕ} {c : Composition n} :
    IsLowerCarlitzArndt k c ↔ PairwiseEvenRel (diffGe k) c.blocks := Iff.rfl

/-- Decidability of `Papers.arxiv_2512_12354.IsLowerCarlitzArndt`. -/
instance instDecidablePredIsLowerCarlitzArndt (k n : ℕ) :
    DecidablePred (IsLowerCarlitzArndt k (n := n)) :=
  fun c ↦ inferInstanceAs (Decidable (PairwiseEvenRel (diffGe k) c.blocks))

/-- The subtype of lower-bounded generalized Carlitz--Arndt compositions `CA_{\ge k}(n)`. -/
abbrev LowerCarlitzArndt (k n : ℕ) := { c : Composition n // IsLowerCarlitzArndt k c }

/-- The finite set of compositions in `CA_{\ge k}(n)`. -/
def lowerCarlitzArndtFinset (k n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter (IsLowerCarlitzArndt k)

theorem lowerCarlitzArndtFinset_def (k n : ℕ) :
    lowerCarlitzArndtFinset k n = Finset.univ.filter (IsLowerCarlitzArndt k) := rfl

@[simp, grind =] theorem mem_lowerCarlitzArndtFinset_iff {k n : ℕ} {c : Composition n} :
    c ∈ lowerCarlitzArndtFinset k n ↔ IsLowerCarlitzArndt k c := by simp [lowerCarlitzArndtFinset]

/-- The number `ca_{\ge k}(n)` of compositions in `CA_{\ge k}(n)`. -/
def caLowerCount (k n : ℕ) : ℕ := Fintype.card (LowerCarlitzArndt k n)

theorem caLowerCount_def (k n : ℕ) :
    caLowerCount k n = Fintype.card (LowerCarlitzArndt k n) := rfl

theorem caLowerCount_eq_card_finset (k n : ℕ) :
    caLowerCount k n = (lowerCarlitzArndtFinset k n).card := by
  rw [caLowerCount_def, lowerCarlitzArndtFinset_def, Fintype.card_subtype]

/-- Odd-length compositions in `CA_{\ge k}(n)`. -/
abbrev LowerCarlitzArndtOdd (k n : ℕ) := { c : LowerCarlitzArndt k n // c.1.length % 2 = 1 }

/-- Even-length compositions in `CA_{\ge k}(n)`. -/
abbrev LowerCarlitzArndtEven (k n : ℕ) := { c : LowerCarlitzArndt k n // c.1.length % 2 = 0 }

/-- The number `ca^o_{\ge k}(n)` of odd-length compositions in `CA_{\ge k}(n)`. -/
def caLowerOddCount (k n : ℕ) : ℕ := Fintype.card (LowerCarlitzArndtOdd k n)

theorem caLowerOddCount_def (k n : ℕ) :
    caLowerOddCount k n = Fintype.card (LowerCarlitzArndtOdd k n) := rfl

/-- The number `ca^e_{\ge k}(n)` of even-length compositions in `CA_{\ge k}(n)`. -/
def caLowerEvenCount (k n : ℕ) : ℕ := Fintype.card (LowerCarlitzArndtEven k n)

theorem caLowerEvenCount_def (k n : ℕ) :
    caLowerEvenCount k n = Fintype.card (LowerCarlitzArndtEven k n) := rfl

/-- Parity decomposition `CA_{\ge k}(n) ≃ CA^o_{\ge k}(n) ⊕ CA^e_{\ge k}(n)`. -/
def lowerCarlitzArndtEquivOddSumEven (k n : ℕ) :
    LowerCarlitzArndt k n ≃ LowerCarlitzArndtOdd k n ⊕ LowerCarlitzArndtEven k n :=
  subtypeEquivOddSumEven (IsLowerCarlitzArndt k)

@[simp] theorem lowerCarlitzArndtEquivOddSumEven_symm_inl (k n : ℕ)
    (c : LowerCarlitzArndtOdd k n) :
    (lowerCarlitzArndtEquivOddSumEven k n).symm (Sum.inl c) = c.1 := rfl

@[simp] theorem lowerCarlitzArndtEquivOddSumEven_symm_inr (k n : ℕ)
    (c : LowerCarlitzArndtEven k n) :
    (lowerCarlitzArndtEquivOddSumEven k n).symm (Sum.inr c) = c.1 := rfl

/-- Parity count split `ca_{\ge k}(n) = ca^o_{\ge k}(n) + ca^e_{\ge k}(n)`. -/
theorem caLowerCount_eq_odd_add_even (k n : ℕ) :
    caLowerCount k n = caLowerOddCount k n + caLowerEvenCount k n := by
  rw [caLowerCount_def, caLowerOddCount_def, caLowerEvenCount_def,
    Fintype.card_congr (lowerCarlitzArndtEquivOddSumEven k n), Fintype.card_sum]

/-- Bijection between `LowerCarlitzArndt k n` and
`(posCompositions n).filter (PairwiseEvenRel (diffGe k))`. -/
def lowerCarlitzArndtEquivPosCompositionsFilter (k n : ℕ) :
    LowerCarlitzArndt k n ≃
      { K : List ℕ // K ∈ (posCompositions n).filter (PairwiseEvenRel (diffGe k)) } :=
  subtypeEquivPosCompositionsFilter (IsLowerCarlitzArndt k) (PairwiseEvenRel (diffGe k)) fun _ ↦
    isLowerCarlitzArndt_iff k

@[simp] theorem lowerCarlitzArndtEquivPosCompositionsFilter_apply (k n : ℕ)
    (c : LowerCarlitzArndt k n) :
    ((lowerCarlitzArndtEquivPosCompositionsFilter k n c :
      { K : List ℕ // K ∈ (posCompositions n).filter (PairwiseEvenRel (diffGe k)) }) : List ℕ) =
      c.1.blocks := rfl

@[simp] theorem lowerCarlitzArndtEquivPosCompositionsFilter_symm_apply_blocks (k n : ℕ)
    (K : { K : List ℕ // K ∈ (posCompositions n).filter (PairwiseEvenRel (diffGe k)) }) :
    ((lowerCarlitzArndtEquivPosCompositionsFilter k n).symm K).1.blocks = K.1 := rfl

theorem caLowerCount_eq_card_posCompositions_filter (k n : ℕ) :
    caLowerCount k n = ((posCompositions n).filter (PairwiseEvenRel (diffGe k))).card :=
  card_subtype_eq_card_posCompositions_filter (IsLowerCarlitzArndt k)
    (PairwiseEvenRel (diffGe k)) fun _ ↦ isLowerCarlitzArndt_iff k

theorem caLowerOddCount_eq_card_posCompositions_filter (k n : ℕ) :
    caLowerOddCount k n =
      ((posCompositions n).filter fun K ↦
        PairwiseEvenRel (diffGe k) K ∧ K.length % 2 = 1).card :=
  card_parity_subtype_eq_card_posCompositions_filter (IsLowerCarlitzArndt k)
    (PairwiseEvenRel (diffGe k)) (fun _ ↦ isLowerCarlitzArndt_iff k) 1

theorem caLowerEvenCount_eq_card_posCompositions_filter (k n : ℕ) :
    caLowerEvenCount k n =
      ((posCompositions n).filter fun K ↦
        PairwiseEvenRel (diffGe k) K ∧ K.length % 2 = 0).card :=
  card_parity_subtype_eq_card_posCompositions_filter (IsLowerCarlitzArndt k)
    (PairwiseEvenRel (diffGe k)) (fun _ ↦ isLowerCarlitzArndt_iff k) 0

/-! #### Remark variant: odd-length compositions with last part at least `k` -/

/-- Variant of `IsLowerCarlitzArndt` where odd-length compositions must additionally have their
final part at least `k`. -/
def IsLowerCarlitzArndtLastGe (k : ℕ) {n : ℕ} (c : Composition n) : Prop :=
  IsLowerCarlitzArndt k c ∧ (c.length % 2 = 1 → ∀ x, c.blocks.getLast? = some x → k ≤ x)

theorem isLowerCarlitzArndtLastGe_def (k : ℕ) {n : ℕ} (c : Composition n) :
    IsLowerCarlitzArndtLastGe k c ↔
      IsLowerCarlitzArndt k c ∧ (c.length % 2 = 1 → ∀ x, c.blocks.getLast? = some x → k ≤ x) :=
  Iff.rfl

@[simp, grind =] theorem isLowerCarlitzArndtLastGe_iff (k : ℕ) {n : ℕ} {c : Composition n} :
    IsLowerCarlitzArndtLastGe k c ↔
      PairwiseEvenRel (diffGe k) c.blocks ∧
        (c.length % 2 = 1 → ∀ x, c.blocks.getLast? = some x → k ≤ x) := Iff.rfl

private instance instDecidableForallOptionEqSome {α : Type*} (P : α → Prop)
    [DecidablePred P] (o : Option α) : Decidable (∀ x, o = some x → P x) :=
  match o with
  | none => isTrue fun _ h ↦ by cases h
  | some a =>
    decidable_of_iff (P a) ⟨fun ha x hx ↦ by cases hx; exact ha, fun h ↦ h a rfl⟩

/-- Decidability of `Papers.arxiv_2512_12354.IsLowerCarlitzArndtLastGe`. -/
instance instDecidablePredIsLowerCarlitzArndtLastGe (k n : ℕ) :
    DecidablePred (IsLowerCarlitzArndtLastGe k (n := n)) :=
  fun c ↦ inferInstanceAs (Decidable (PairwiseEvenRel (diffGe k) c.blocks ∧
    (c.length % 2 = 1 → ∀ x, c.blocks.getLast? = some x → k ≤ x)))

/-- The subtype of compositions satisfying `IsLowerCarlitzArndtLastGe k`. -/
abbrev LowerCarlitzArndtLastGe (k n : ℕ) :=
  { c : Composition n // IsLowerCarlitzArndtLastGe k c }

/-- The finite set of compositions satisfying `IsLowerCarlitzArndtLastGe k`. -/
def lowerCarlitzArndtLastGeFinset (k n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter (IsLowerCarlitzArndtLastGe k)

theorem lowerCarlitzArndtLastGeFinset_def (k n : ℕ) :
    lowerCarlitzArndtLastGeFinset k n = Finset.univ.filter (IsLowerCarlitzArndtLastGe k) := rfl

@[simp, grind =] theorem mem_lowerCarlitzArndtLastGeFinset_iff {k n : ℕ} {c : Composition n} :
    c ∈ lowerCarlitzArndtLastGeFinset k n ↔ IsLowerCarlitzArndtLastGe k c := by
  simp [lowerCarlitzArndtLastGeFinset]

/-- Cardinality of `LowerCarlitzArndtLastGe k n`. -/
def caLowerLastGeCount (k n : ℕ) : ℕ := Fintype.card (LowerCarlitzArndtLastGe k n)

theorem caLowerLastGeCount_def (k n : ℕ) :
    caLowerLastGeCount k n = Fintype.card (LowerCarlitzArndtLastGe k n) := rfl

/-- Odd-length compositions in `LowerCarlitzArndtLastGe k n`. -/
abbrev LowerCarlitzArndtLastGeOdd (k n : ℕ) :=
  { c : LowerCarlitzArndtLastGe k n // c.1.length % 2 = 1 }

/-- Even-length compositions in `LowerCarlitzArndtLastGe k n`. -/
abbrev LowerCarlitzArndtLastGeEven (k n : ℕ) :=
  { c : LowerCarlitzArndtLastGe k n // c.1.length % 2 = 0 }

/-- Cardinality of `LowerCarlitzArndtLastGeOdd k n`. -/
def caLowerLastGeOddCount (k n : ℕ) : ℕ := Fintype.card (LowerCarlitzArndtLastGeOdd k n)

theorem caLowerLastGeOddCount_def (k n : ℕ) :
    caLowerLastGeOddCount k n = Fintype.card (LowerCarlitzArndtLastGeOdd k n) := rfl

/-- Cardinality of `LowerCarlitzArndtLastGeEven k n`. -/
def caLowerLastGeEvenCount (k n : ℕ) : ℕ := Fintype.card (LowerCarlitzArndtLastGeEven k n)

theorem caLowerLastGeEvenCount_def (k n : ℕ) :
    caLowerLastGeEvenCount k n = Fintype.card (LowerCarlitzArndtLastGeEven k n) := rfl

/-- Parity decomposition of `LowerCarlitzArndtLastGe k n`. -/
def lowerCarlitzArndtLastGeEquivOddSumEven (k n : ℕ) :
    LowerCarlitzArndtLastGe k n ≃
      LowerCarlitzArndtLastGeOdd k n ⊕ LowerCarlitzArndtLastGeEven k n :=
  subtypeEquivOddSumEven (IsLowerCarlitzArndtLastGe k)

@[simp] theorem lowerCarlitzArndtLastGeEquivOddSumEven_symm_inl (k n : ℕ)
    (c : LowerCarlitzArndtLastGeOdd k n) :
    (lowerCarlitzArndtLastGeEquivOddSumEven k n).symm (Sum.inl c) = c.1 := rfl

@[simp] theorem lowerCarlitzArndtLastGeEquivOddSumEven_symm_inr (k n : ℕ)
    (c : LowerCarlitzArndtLastGeEven k n) :
    (lowerCarlitzArndtLastGeEquivOddSumEven k n).symm (Sum.inr c) = c.1 := rfl

/-- Parity count split for `caLowerLastGeCount`. -/
theorem caLowerLastGeCount_eq_odd_add_even (k n : ℕ) :
    caLowerLastGeCount k n = caLowerLastGeOddCount k n + caLowerLastGeEvenCount k n := by
  rw [caLowerLastGeCount_def, caLowerLastGeOddCount_def, caLowerLastGeEvenCount_def,
    Fintype.card_congr (lowerCarlitzArndtLastGeEquivOddSumEven k n), Fintype.card_sum]

/-- Even-length compositions in `LowerCarlitzArndtLastGe k n` agree identically with
`LowerCarlitzArndtEven k n`. -/
def lowerCarlitzArndtLastGeEvenEquivLowerEven (k n : ℕ) :
    LowerCarlitzArndtLastGeEven k n ≃ LowerCarlitzArndtEven k n where
  toFun c := ⟨⟨c.1.1, c.1.2.1⟩, c.2⟩
  invFun c := ⟨⟨c.1.1, c.1.2, fun hodd ↦ by omega⟩, c.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)

@[simp] theorem lowerCarlitzArndtLastGeEvenEquivLowerEven_apply (k n : ℕ)
    (c : LowerCarlitzArndtLastGeEven k n) :
    (lowerCarlitzArndtLastGeEvenEquivLowerEven k n c).1.1 = c.1.1 := rfl

@[simp] theorem lowerCarlitzArndtLastGeEvenEquivLowerEven_symm_apply (k n : ℕ)
    (c : LowerCarlitzArndtEven k n) :
    ((lowerCarlitzArndtLastGeEvenEquivLowerEven k n).symm c).1.1 = c.1.1 := rfl

/-- The even-length count of `LowerCarlitzArndtLastGe k n` agrees with `caLowerEvenCount k n`. -/
theorem caLowerLastGeEvenCount_eq_caLowerEvenCount (k n : ℕ) :
    caLowerLastGeEvenCount k n = caLowerEvenCount k n := by
  rw [caLowerLastGeEvenCount_def, caLowerEvenCount_def,
    Fintype.card_congr (lowerCarlitzArndtLastGeEvenEquivLowerEven k n)]

/-- Bijection between `LowerCarlitzArndtLastGe k n` and a filtered `posCompositions n` finset. -/
def lowerCarlitzArndtLastGeEquivPosCompositionsFilter (k n : ℕ) :
    LowerCarlitzArndtLastGe k n ≃
      { K : List ℕ // K ∈ (posCompositions n).filter fun K ↦
        PairwiseEvenRel (diffGe k) K ∧ (K.length % 2 = 1 → ∀ x, K.getLast? = some x → k ≤ x) } :=
  subtypeEquivPosCompositionsFilter (IsLowerCarlitzArndtLastGe k)
    (fun K ↦ PairwiseEvenRel (diffGe k) K ∧
      (K.length % 2 = 1 → ∀ x, K.getLast? = some x → k ≤ x))
    fun _ ↦ isLowerCarlitzArndtLastGe_iff k

@[simp] theorem lowerCarlitzArndtLastGeEquivPosCompositionsFilter_apply (k n : ℕ)
    (c : LowerCarlitzArndtLastGe k n) :
    ((lowerCarlitzArndtLastGeEquivPosCompositionsFilter k n c :
      { K : List ℕ // K ∈ (posCompositions n).filter fun K ↦
        PairwiseEvenRel (diffGe k) K ∧
          (K.length % 2 = 1 → ∀ x, K.getLast? = some x → k ≤ x) }) : List ℕ) = c.1.blocks := rfl

@[simp] theorem lowerCarlitzArndtLastGeEquivPosCompositionsFilter_symm_apply_blocks (k n : ℕ)
    (K : { K : List ℕ // K ∈ (posCompositions n).filter fun K ↦
      PairwiseEvenRel (diffGe k) K ∧
        (K.length % 2 = 1 → ∀ x, K.getLast? = some x → k ≤ x) }) :
    ((lowerCarlitzArndtLastGeEquivPosCompositionsFilter k n).symm K).1.blocks = K.1 := rfl

theorem caLowerLastGeCount_eq_card_posCompositions_filter (k n : ℕ) :
    caLowerLastGeCount k n =
      ((posCompositions n).filter fun K ↦
        PairwiseEvenRel (diffGe k) K ∧
          (K.length % 2 = 1 → ∀ x, K.getLast? = some x → k ≤ x)).card := by
  rw [caLowerLastGeCount_def,
    Fintype.card_congr (lowerCarlitzArndtLastGeEquivPosCompositionsFilter k n), Fintype.card_coe]

/-! #### Upper-bounded generalized Carlitz--Arndt compositions -/

/-- A composition `c : Composition n` lies in `CA_{\le k}(n)` if `|c_{2i-1} - c_{2i}| ≤ k` for
every consecutive disjoint pair of parts, leaving the last part unrestricted if `c.length` is
odd. -/
def IsUpperCarlitzArndt (k : ℕ) {n : ℕ} (c : Composition n) : Prop :=
  PairwiseEvenRel (diffLe k) c.blocks

theorem isUpperCarlitzArndt_def (k : ℕ) {n : ℕ} (c : Composition n) :
    IsUpperCarlitzArndt k c ↔ PairwiseEvenRel (diffLe k) c.blocks := Iff.rfl

@[simp, grind =] theorem isUpperCarlitzArndt_iff (k : ℕ) {n : ℕ} {c : Composition n} :
    IsUpperCarlitzArndt k c ↔ PairwiseEvenRel (diffLe k) c.blocks := Iff.rfl

/-- Decidability of `Papers.arxiv_2512_12354.IsUpperCarlitzArndt`. -/
instance instDecidablePredIsUpperCarlitzArndt (k n : ℕ) :
    DecidablePred (IsUpperCarlitzArndt k (n := n)) :=
  fun c ↦ inferInstanceAs (Decidable (PairwiseEvenRel (diffLe k) c.blocks))

/-- The subtype of upper-bounded generalized Carlitz--Arndt compositions `CA_{\le k}(n)`. -/
abbrev UpperCarlitzArndt (k n : ℕ) := { c : Composition n // IsUpperCarlitzArndt k c }

/-- The finite set of compositions in `CA_{\le k}(n)`. -/
def upperCarlitzArndtFinset (k n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter (IsUpperCarlitzArndt k)

theorem upperCarlitzArndtFinset_def (k n : ℕ) :
    upperCarlitzArndtFinset k n = Finset.univ.filter (IsUpperCarlitzArndt k) := rfl

@[simp, grind =] theorem mem_upperCarlitzArndtFinset_iff {k n : ℕ} {c : Composition n} :
    c ∈ upperCarlitzArndtFinset k n ↔ IsUpperCarlitzArndt k c := by simp [upperCarlitzArndtFinset]

/-- The number `ca_{\le k}(n)` of compositions in `CA_{\le k}(n)`. -/
def caUpperCount (k n : ℕ) : ℕ := Fintype.card (UpperCarlitzArndt k n)

theorem caUpperCount_def (k n : ℕ) :
    caUpperCount k n = Fintype.card (UpperCarlitzArndt k n) := rfl

theorem caUpperCount_eq_card_finset (k n : ℕ) :
    caUpperCount k n = (upperCarlitzArndtFinset k n).card := by
  rw [caUpperCount_def, upperCarlitzArndtFinset_def, Fintype.card_subtype]

/-- Odd-length compositions in `CA_{\le k}(n)`. -/
abbrev UpperCarlitzArndtOdd (k n : ℕ) := { c : UpperCarlitzArndt k n // c.1.length % 2 = 1 }

/-- Even-length compositions in `CA_{\le k}(n)`. -/
abbrev UpperCarlitzArndtEven (k n : ℕ) := { c : UpperCarlitzArndt k n // c.1.length % 2 = 0 }

/-- The number `ca^o_{\le k}(n)` of odd-length compositions in `CA_{\le k}(n)`. -/
def caUpperOddCount (k n : ℕ) : ℕ := Fintype.card (UpperCarlitzArndtOdd k n)

theorem caUpperOddCount_def (k n : ℕ) :
    caUpperOddCount k n = Fintype.card (UpperCarlitzArndtOdd k n) := rfl

/-- The number `ca^e_{\le k}(n)` of even-length compositions in `CA_{\le k}(n)`. -/
def caUpperEvenCount (k n : ℕ) : ℕ := Fintype.card (UpperCarlitzArndtEven k n)

theorem caUpperEvenCount_def (k n : ℕ) :
    caUpperEvenCount k n = Fintype.card (UpperCarlitzArndtEven k n) := rfl

/-- Parity decomposition `CA_{\le k}(n) ≃ CA^o_{\le k}(n) ⊕ CA^e_{\le k}(n)`. -/
def upperCarlitzArndtEquivOddSumEven (k n : ℕ) :
    UpperCarlitzArndt k n ≃ UpperCarlitzArndtOdd k n ⊕ UpperCarlitzArndtEven k n :=
  subtypeEquivOddSumEven (IsUpperCarlitzArndt k)

@[simp] theorem upperCarlitzArndtEquivOddSumEven_symm_inl (k n : ℕ)
    (c : UpperCarlitzArndtOdd k n) :
    (upperCarlitzArndtEquivOddSumEven k n).symm (Sum.inl c) = c.1 := rfl

@[simp] theorem upperCarlitzArndtEquivOddSumEven_symm_inr (k n : ℕ)
    (c : UpperCarlitzArndtEven k n) :
    (upperCarlitzArndtEquivOddSumEven k n).symm (Sum.inr c) = c.1 := rfl

/-- Parity count split `ca_{\le k}(n) = ca^o_{\le k}(n) + ca^e_{\le k}(n)`. -/
theorem caUpperCount_eq_odd_add_even (k n : ℕ) :
    caUpperCount k n = caUpperOddCount k n + caUpperEvenCount k n := by
  rw [caUpperCount_def, caUpperOddCount_def, caUpperEvenCount_def,
    Fintype.card_congr (upperCarlitzArndtEquivOddSumEven k n), Fintype.card_sum]

/-- Bijection between `UpperCarlitzArndt k n` and
`(posCompositions n).filter (PairwiseEvenRel (diffLe k))`. -/
def upperCarlitzArndtEquivPosCompositionsFilter (k n : ℕ) :
    UpperCarlitzArndt k n ≃
      { K : List ℕ // K ∈ (posCompositions n).filter (PairwiseEvenRel (diffLe k)) } :=
  subtypeEquivPosCompositionsFilter (IsUpperCarlitzArndt k) (PairwiseEvenRel (diffLe k)) fun _ ↦
    isUpperCarlitzArndt_iff k

@[simp] theorem upperCarlitzArndtEquivPosCompositionsFilter_apply (k n : ℕ)
    (c : UpperCarlitzArndt k n) :
    ((upperCarlitzArndtEquivPosCompositionsFilter k n c :
      { K : List ℕ // K ∈ (posCompositions n).filter (PairwiseEvenRel (diffLe k)) }) : List ℕ) =
      c.1.blocks := rfl

@[simp] theorem upperCarlitzArndtEquivPosCompositionsFilter_symm_apply_blocks (k n : ℕ)
    (K : { K : List ℕ // K ∈ (posCompositions n).filter (PairwiseEvenRel (diffLe k)) }) :
    ((upperCarlitzArndtEquivPosCompositionsFilter k n).symm K).1.blocks = K.1 := rfl

theorem caUpperCount_eq_card_posCompositions_filter (k n : ℕ) :
    caUpperCount k n = ((posCompositions n).filter (PairwiseEvenRel (diffLe k))).card :=
  card_subtype_eq_card_posCompositions_filter (IsUpperCarlitzArndt k)
    (PairwiseEvenRel (diffLe k)) fun _ ↦ isUpperCarlitzArndt_iff k

theorem caUpperOddCount_eq_card_posCompositions_filter (k n : ℕ) :
    caUpperOddCount k n =
      ((posCompositions n).filter fun K ↦
        PairwiseEvenRel (diffLe k) K ∧ K.length % 2 = 1).card :=
  card_parity_subtype_eq_card_posCompositions_filter (IsUpperCarlitzArndt k)
    (PairwiseEvenRel (diffLe k)) (fun _ ↦ isUpperCarlitzArndt_iff k) 1

theorem caUpperEvenCount_eq_card_posCompositions_filter (k n : ℕ) :
    caUpperEvenCount k n =
      ((posCompositions n).filter fun K ↦
        PairwiseEvenRel (diffLe k) K ∧ K.length % 2 = 0).card :=
  card_parity_subtype_eq_card_posCompositions_filter (IsUpperCarlitzArndt k)
    (PairwiseEvenRel (diffLe k)) (fun _ ↦ isUpperCarlitzArndt_iff k) 0

end Papers.arxiv_2512_12354
