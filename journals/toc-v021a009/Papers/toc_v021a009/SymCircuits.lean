module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Kulikov, Ivan Mikhailin, Andrey
   Mokhov, and Vladimir V. Podolskii, "Complexity of Linear Operators", toc-v021a009, DOI:
   https://doi.org/10.4086/toc.2025.v021a009. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a009.IncreasingCircuit
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Symmetric Idempotent Circuits and Reordering Infrastructure (Section 4.6)

This module provides the algebraic and combinatorial infrastructure for Section 4.6 of
Kulikov–Mikhailin–Mokhov–Podolskii (*Complexity of Linear Operators*, Theory of Computing,
Vol. 21, Article 9, 2025, `doi:10.4086/toc.2025.v021a009`):

- **Free idempotent commutative congruence `X_sym`** (`symCon`, `commQuot`,
  `commQuot_eq_symCon`);
- **Lemma 4.17 (Step 1)** (`lemma_4_17_range_to_idem`): reconstructing any range circuit over
  `X_sym` into a range circuit of no greater size over any idempotent congruence `c`;
- **Symmetric circuit model `SymCircuit`** over `(Finset (Fin n), ∪)` with bijection to
  `BinSemigroupCircuit`, range-set / gap predicates, base-encoded lexicographic semi-invariant
  `gateScore`, unified gate deletion `removeGate`, reachability `Reach`, and stable bucket
  topological permutation `ofPerm` / `exists_bucketPerm`.
-/

public section

namespace Papers.toc_v021a009

open Cslib.Circuits

/-! ## The Free Idempotent Commutative Congruence `symCon` (`X_sym`) -/

/-- The congruence `X_sym` on `FreeSemigroup (Fin n)` identifying words with identical variable
sets (`wordVars W₁ = wordVars W₂`). -/
def symCon (n : ℕ) : Con (FreeSemigroup (Fin n)) where
  r W₁ W₂ := wordVars W₁ = wordVars W₂
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  mul' h₁ h₂ := by
    rw [wordVars_mul, wordVars_mul, h₁, h₂]

theorem symCon_iff {n : ℕ} (W₁ W₂ : FreeSemigroup (Fin n)) :
    symCon n W₁ W₂ ↔ wordVars W₁ = wordVars W₂ :=
  Iff.rfl

theorem isIdempotentCon_symCon (n : ℕ) : IsIdempotentCon (symCon n) := by
  intro W
  rw [symCon_iff, wordVars_mul, Finset.union_idempotent]

theorem le_symCon_of_stronglyNonCommutative {n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hc : IsStronglyNonCommutative c) : c ≤ symCon n :=
  fun _ _ h ↦ stronglyNonCommutative_wordVars_eq hc h

/-- Commutative quotient `X_sym` obtained by factorizing `c` by `x_a * x_b ~ x_b * x_a`. -/
def commQuot {n : ℕ} (c : Con (FreeSemigroup (Fin n))) : Con (FreeSemigroup (Fin n)) :=
  conGen fun W₁ W₂ ↦
    c W₁ W₂ ∨ ∃ a b : Fin n,
      W₁ = FreeSemigroup.of a * FreeSemigroup.of b ∧
      W₂ = FreeSemigroup.of b * FreeSemigroup.of a

theorem le_commQuot {n : ℕ} (c : Con (FreeSemigroup (Fin n))) : c ≤ commQuot c := by
  intro W₁ W₂ h
  have hle : (fun W₁ W₂ ↦ c W₁ W₂ ∨ ∃ a b : Fin n,
      W₁ = FreeSemigroup.of a * FreeSemigroup.of b ∧
      W₂ = FreeSemigroup.of b * FreeSemigroup.of a) ≤ commQuot c := Con.le_conGen
  exact hle W₁ W₂ (Or.inl h)

private theorem commQuot_of_comm {n : ℕ} (c : Con (FreeSemigroup (Fin n))) (a b : Fin n) :
    commQuot c (FreeSemigroup.of a * FreeSemigroup.of b)
      (FreeSemigroup.of b * FreeSemigroup.of a) := by
  have hle : (fun W₁ W₂ ↦ c W₁ W₂ ∨ ∃ x y : Fin n,
      W₁ = FreeSemigroup.of x * FreeSemigroup.of y ∧
      W₂ = FreeSemigroup.of y * FreeSemigroup.of x) ≤ commQuot c := Con.le_conGen
  exact hle _ _ (Or.inr ⟨a, b, rfl, rfl⟩)

private theorem freeSemigroup_ind {α : Type*} {P : FreeSemigroup α → Prop}
    (h_of : ∀ a, P (FreeSemigroup.of a))
    (h_cons : ∀ a W, P W → P (FreeSemigroup.of a * W)) (W : FreeSemigroup α) : P W := by
  have haux : ∀ (l : List α) (hl : l ≠ []), P (freeSemigroupOfList l hl) := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a t ih =>
      intro _
      cases t with
      | nil =>
        have h1 : freeSemigroupOfList [a] (List.cons_ne_nil a []) = FreeSemigroup.of a :=
          wordList_injective (by simp [wordList_freeSemigroupOfList, wordList_of])
        rw [h1]; exact h_of a
      | cons b t' =>
        have h1 : freeSemigroupOfList (a :: b :: t') (List.cons_ne_nil a _) =
            FreeSemigroup.of a * freeSemigroupOfList (b :: t') (List.cons_ne_nil b t') :=
          wordList_injective (by simp [wordList_freeSemigroupOfList, wordList_mul, wordList_of])
        rw [h1]; exact h_cons a _ (ih (List.cons_ne_nil b t'))
  have hW : W = freeSemigroupOfList (wordList W) (wordList_ne_nil W) :=
    wordList_injective (wordList_freeSemigroupOfList _ _).symm
  rw [hW]; exact haux (wordList W) (wordList_ne_nil W)

private theorem commQuot_of_mul_comm {n : ℕ} (c : Con (FreeSemigroup (Fin n)))
    (a : Fin n) (W : FreeSemigroup (Fin n)) :
    commQuot c (FreeSemigroup.of a * W) (W * FreeSemigroup.of a) := by
  refine freeSemigroup_ind
    (P := fun W ↦ commQuot c (FreeSemigroup.of a * W) (W * FreeSemigroup.of a))
    (fun b ↦ commQuot_of_comm c a b) (fun b U ih ↦ ?_) W
  have h1 : commQuot c (FreeSemigroup.of a * (FreeSemigroup.of b * U))
      ((FreeSemigroup.of a * FreeSemigroup.of b) * U) := by
    rw [mul_assoc]; exact (commQuot c).refl _
  have h2 : commQuot c ((FreeSemigroup.of a * FreeSemigroup.of b) * U)
      ((FreeSemigroup.of b * FreeSemigroup.of a) * U) :=
    (commQuot c).mul (commQuot_of_comm c a b) ((commQuot c).refl U)
  have h3 : commQuot c ((FreeSemigroup.of b * FreeSemigroup.of a) * U)
      (FreeSemigroup.of b * (FreeSemigroup.of a * U)) := by
    rw [mul_assoc]; exact (commQuot c).refl _
  have h4 : commQuot c (FreeSemigroup.of b * (FreeSemigroup.of a * U))
      (FreeSemigroup.of b * (U * FreeSemigroup.of a)) :=
    (commQuot c).mul ((commQuot c).refl _) ih
  have h5 : commQuot c (FreeSemigroup.of b * (U * FreeSemigroup.of a))
      ((FreeSemigroup.of b * U) * FreeSemigroup.of a) := by
    rw [mul_assoc]; exact (commQuot c).refl _
  exact (commQuot c).trans h1 ((commQuot c).trans h2
    ((commQuot c).trans h3 ((commQuot c).trans h4 h5)))

private theorem commQuot_mul_comm {n : ℕ} (c : Con (FreeSemigroup (Fin n)))
    (W₁ W₂ : FreeSemigroup (Fin n)) :
    commQuot c (W₁ * W₂) (W₂ * W₁) := by
  refine freeSemigroup_ind
    (P := fun W₁ ↦ commQuot c (W₁ * W₂) (W₂ * W₁))
    (fun a ↦ commQuot_of_mul_comm c a W₂) (fun a U ih ↦ ?_) W₁
  have h1 : commQuot c ((FreeSemigroup.of a * U) * W₂) (FreeSemigroup.of a * (U * W₂)) := by
    rw [mul_assoc]; exact (commQuot c).refl _
  have h2 : commQuot c (FreeSemigroup.of a * (U * W₂)) (FreeSemigroup.of a * (W₂ * U)) :=
    (commQuot c).mul ((commQuot c).refl _) ih
  have h3 : commQuot c (FreeSemigroup.of a * (W₂ * U)) ((FreeSemigroup.of a * W₂) * U) := by
    rw [mul_assoc]; exact (commQuot c).refl _
  have h4 : commQuot c ((FreeSemigroup.of a * W₂) * U) ((W₂ * FreeSemigroup.of a) * U) :=
    (commQuot c).mul (commQuot_of_mul_comm c a W₂) ((commQuot c).refl _)
  have h5 : commQuot c ((W₂ * FreeSemigroup.of a) * U) (W₂ * (FreeSemigroup.of a * U)) := by
    rw [mul_assoc]; exact (commQuot c).refl _
  exact (commQuot c).trans h1 ((commQuot c).trans h2
    ((commQuot c).trans h3 ((commQuot c).trans h4 h5)))

private theorem commQuot_incWord_mul_of {n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hidem : IsIdempotentCon c) (S : Finset (Fin n)) (hS : S.Nonempty) (j : Fin n) :
    commQuot c (incWord S hS * FreeSemigroup.of j)
      (incWord (insert j S) (Finset.insert_nonempty j S)) := by
  have hidemQ : ∀ W, commQuot c (W * W) W := fun W ↦ le_commQuot c (hidem W)
  let L := S.filter (· < j)
  let R := S.filter (j < ·)
  have hLR : ∀ a ∈ L, ∀ b ∈ R, a < b := fun a ha b hb ↦
    lt_trans (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hLj : ∀ a ∈ L, ∀ b ∈ ({j} : Finset (Fin n)), a < b := fun a ha b hb ↦ by
    rw [Finset.mem_singleton.mp hb]; exact (Finset.mem_filter.mp ha).2
  have hjR : ∀ a ∈ ({j} : Finset (Fin n)), ∀ b ∈ R, a < b := fun a ha b hb ↦ by
    rw [Finset.mem_singleton.mp ha]; exact (Finset.mem_filter.mp hb).2
  have hins : L ∪ {j} ∪ R = insert j S := by
    ext x
    simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_insert]
    rcases lt_trichotomy x j with hlt | rfl | hgt
    · constructor
      · rintro ((⟨hx, _⟩ | h) | ⟨_, hg⟩)
        · exact Or.inr hx
        · exact absurd h (ne_of_lt hlt)
        · exact absurd (lt_trans hlt hg) (lt_irrefl _)
      · rintro (h | hx)
        · exact absurd h (ne_of_lt hlt)
        · exact Or.inl (Or.inl ⟨hx, hlt⟩)
    · simp
    · constructor
      · rintro ((⟨_, hl⟩ | h) | ⟨hx, _⟩)
        · exact absurd (lt_trans hl hgt) (lt_irrefl _)
        · exact absurd h.symm (ne_of_lt hgt)
        · exact Or.inr hx
      · rintro (h | hx)
        · exact absurd h.symm (ne_of_lt hgt)
        · exact Or.inr ⟨hx, hgt⟩
  by_cases hjS : j ∈ S
  · have hS_eq : insert j S = S := Finset.insert_eq_of_mem hjS
    have hS_split : L ∪ {j} ∪ R = S := hins.trans hS_eq
    rw [incWord_congr hS_eq _ hS]
    by_cases hL : L.Nonempty
    · by_cases hR : R.Nonempty
      · have heq : incWord S hS = incWord L hL * FreeSemigroup.of j * incWord R hR := by
          rw [← incWord_of_singleton j, incWord_mul_lt L {j} hL _ hLj,
            incWord_mul_lt (L ∪ {j}) R _ hR (fun x hx b hb ↦ by
              rcases Finset.mem_union.mp hx with hxL | hxj
              · exact hLR x hxL b hb
              · exact hjR x hxj b hb)]
          exact incWord_congr hS_split.symm hS _
        rw [heq]
        have h1 : commQuot c (incWord L hL * FreeSemigroup.of j * incWord R hR *
            FreeSemigroup.of j)
            (incWord L hL * (FreeSemigroup.of j * FreeSemigroup.of j) * incWord R hR) := by
          have hc1 := commQuot_mul_comm c (incWord R hR) (FreeSemigroup.of j)
          have hstep := (commQuot c).mul ((commQuot c).refl (incWord L hL * FreeSemigroup.of j)) hc1
          have ha1 : incWord L hL * FreeSemigroup.of j * incWord R hR * FreeSemigroup.of j =
              incWord L hL * FreeSemigroup.of j * (incWord R hR * FreeSemigroup.of j) := by
            simp [mul_assoc]
          have ha2 : incWord L hL * FreeSemigroup.of j * (FreeSemigroup.of j * incWord R hR) =
              incWord L hL * (FreeSemigroup.of j * FreeSemigroup.of j) * incWord R hR := by
            simp [mul_assoc]
          rw [ha1, ← ha2]; exact hstep
        exact (commQuot c).trans h1
          ((commQuot c).mul ((commQuot c).mul ((commQuot c).refl _) (hidemQ _))
            ((commQuot c).refl _))
      · rw [Finset.not_nonempty_iff_eq_empty] at hR
        have hS' : L ∪ {j} = S := by rw [← hS_split, hR, Finset.union_empty]
        have heq : incWord S hS = incWord L hL * FreeSemigroup.of j := by
          rw [← incWord_of_singleton j, incWord_mul_lt L {j} hL _ hLj]
          exact incWord_congr hS'.symm hS _
        rw [heq, mul_assoc]
        exact (commQuot c).mul ((commQuot c).refl _) (hidemQ _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hL
      by_cases hR : R.Nonempty
      · have hS' : {j} ∪ R = S := by rw [← hS_split, hL, Finset.empty_union]
        have heq : incWord S hS = FreeSemigroup.of j * incWord R hR := by
          rw [← incWord_of_singleton j, incWord_mul_lt {j} R _ hR hjR]
          exact incWord_congr hS'.symm hS _
        rw [heq]
        have h1 : commQuot c (FreeSemigroup.of j * incWord R hR * FreeSemigroup.of j)
            ((FreeSemigroup.of j * FreeSemigroup.of j) * incWord R hR) := by
          have hc1 := commQuot_mul_comm c (incWord R hR) (FreeSemigroup.of j)
          have hstep := (commQuot c).mul ((commQuot c).refl (FreeSemigroup.of j)) hc1
          simp only [mul_assoc] at hstep ⊢
          exact hstep
        exact (commQuot c).trans h1 ((commQuot c).mul (hidemQ _) ((commQuot c).refl _))
      · rw [Finset.not_nonempty_iff_eq_empty] at hR
        have hS' : {j} = S := by rw [← hS_split, hL, hR, Finset.empty_union, Finset.union_empty]
        rw [incWord_congr hS'.symm hS (Finset.singleton_nonempty j), incWord_of_singleton]
        exact hidemQ _
  · have hS_split : L ∪ R = S := by
      ext x
      simp only [L, R, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hne : x ≠ j := fun h ↦ hjS (h ▸ hx)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hx, hlt⟩
        · exact Or.inr ⟨hx, hgt⟩
    by_cases hL : L.Nonempty
    · by_cases hR : R.Nonempty
      · have h1 : incWord S hS = incWord L hL * incWord R hR := by
          rw [incWord_mul_lt L R hL hR hLR]
          exact incWord_congr hS_split.symm hS _
        have h2 : incWord (insert j S) (Finset.insert_nonempty j S) =
            incWord L hL * FreeSemigroup.of j * incWord R hR := by
          rw [← incWord_of_singleton j, incWord_mul_lt L {j} hL _ hLj,
            incWord_mul_lt (L ∪ {j}) R _ hR (fun x hx b hb ↦ by
              rcases Finset.mem_union.mp hx with hxL | hxj
              · exact hLR x hxL b hb
              · exact hjR x hxj b hb)]
          exact incWord_congr hins.symm _ _
        rw [h1, h2]
        have hc1 := commQuot_mul_comm c (incWord R hR) (FreeSemigroup.of j)
        have hstep := (commQuot c).mul ((commQuot c).refl (incWord L hL)) hc1
        simp only [mul_assoc] at hstep ⊢
        exact hstep
      · rw [Finset.not_nonempty_iff_eq_empty] at hR
        have hS' : L = S := by rw [← hS_split, hR, Finset.union_empty]
        have hins' : L ∪ {j} = insert j S := by rw [← hins, hR, Finset.union_empty]
        have heq : incWord S hS * FreeSemigroup.of j =
            incWord (insert j S) (Finset.insert_nonempty j S) := by
          rw [incWord_congr hS'.symm hS hL, ← incWord_of_singleton j,
            incWord_mul_lt L {j} hL _ hLj]
          exact incWord_congr hins' _ _
        rw [heq]; exact (commQuot c).refl _
    · rw [Finset.not_nonempty_iff_eq_empty] at hL
      have hR : R.Nonempty := by
        have : R = S := by rw [← hS_split, hL, Finset.empty_union]
        rwa [this]
      have hS' : R = S := by rw [← hS_split, hL, Finset.empty_union]
      have hins' : {j} ∪ R = insert j S := by rw [← hins, hL, Finset.empty_union]
      have heq : FreeSemigroup.of j * incWord S hS =
          incWord (insert j S) (Finset.insert_nonempty j S) := by
        rw [incWord_congr hS'.symm hS hR, ← incWord_of_singleton j,
          incWord_mul_lt {j} R _ hR hjR]
        exact incWord_congr hins' _ _
      rw [← heq]
      exact commQuot_mul_comm c (incWord S hS) (FreeSemigroup.of j)

private theorem commQuot_word_eq_incWord {n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hidem : IsIdempotentCon c) (W : FreeSemigroup (Fin n)) :
    commQuot c W (incWord (wordVars W) (wordVars_nonempty W)) := by
  refine freeSemigroup_ind
    (P := fun W ↦ commQuot c W (incWord (wordVars W) (wordVars_nonempty W)))
    (fun j ↦ ?_) (fun j U ih ↦ ?_) W
  · rw [incWord_congr (wordVars_of j) _ (Finset.singleton_nonempty j), incWord_of_singleton]
    exact (commQuot c).refl _
  · have h1 : commQuot c (FreeSemigroup.of j * U) (U * FreeSemigroup.of j) :=
      commQuot_of_mul_comm c j U
    have h2 : commQuot c (U * FreeSemigroup.of j)
        (incWord (wordVars U) (wordVars_nonempty U) * FreeSemigroup.of j) :=
      (commQuot c).mul ih ((commQuot c).refl _)
    have h3 := commQuot_incWord_mul_of hidem (wordVars U) (wordVars_nonempty U) j
    have heq : insert j (wordVars U) = wordVars (FreeSemigroup.of j * U) := by
      rw [wordVars_mul, wordVars_of, Finset.singleton_union]
    rw [incWord_congr heq _ (wordVars_nonempty _)] at h3
    exact (commQuot c).trans h1 ((commQuot c).trans h2 h3)

/-- Factorizing any idempotent strongly non-commutative congruence `c` by commutativity yields
exactly `symCon n` (Section 4.2). -/
theorem commQuot_eq_symCon {n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hc : IsStronglyNonCommutative c) (hidem : IsIdempotentCon c) :
    commQuot c = symCon n := by
  apply le_antisymm
  · refine Con.conGen_le.2 ?_
    intro W₁ W₂ h
    rcases h with hcW | ⟨a, b, rfl, rfl⟩
    · exact stronglyNonCommutative_wordVars_eq hc hcW
    · rw [symCon_iff, wordVars_mul, wordVars_mul, Finset.union_comm]
  · intro W₁ W₂ h
    rw [symCon_iff] at h
    have h1 := commQuot_word_eq_incWord hidem W₁
    have h2 := commQuot_word_eq_incWord hidem W₂
    rw [incWord_congr h (wordVars_nonempty W₁) (wordVars_nonempty W₂)] at h1
    exact (commQuot c).trans h1 ((commQuot c).symm h2)

/-! ## Range Sets and Lemma 4.17 (Step 1: Range Circuits over `X_sym` → Idempotent `X`) -/

/-- Variable set `{j | q.left ≤ j ∧ j ≤ q.right}` of a range `q : Range n`. -/
def rangeSet {n : ℕ} (q : Range n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ q.left ≤ j ∧ j ≤ q.right

theorem mem_rangeSet {n : ℕ} (q : Range n) (j : Fin n) :
    j ∈ rangeSet q ↔ q.left ≤ j ∧ j ≤ q.right := by
  simp [rangeSet]

theorem rangeSet_nonempty {n : ℕ} (q : Range n) : (rangeSet q).Nonempty :=
  ⟨q.left, (mem_rangeSet q q.left).mpr ⟨le_refl _, q.le⟩⟩

theorem wordVars_range_word {n : ℕ} (q : Range n) : wordVars q.word = rangeSet q := by
  rw [range_word_eq_incWord, wordVars_incWord]; rfl

theorem rangeSet_eq_iff {n : ℕ} (q₁ q₂ : Range n) : rangeSet q₁ = rangeSet q₂ ↔ q₁ = q₂ := by
  constructor
  · intro h
    have hl1 : q₁.left ∈ rangeSet q₂ := h ▸ (mem_rangeSet q₁ q₁.left).mpr ⟨le_refl _, q₁.le⟩
    have hl2 : q₂.left ∈ rangeSet q₁ := h.symm ▸ (mem_rangeSet q₂ q₂.left).mpr ⟨le_refl _, q₂.le⟩
    have hr1 : q₁.right ∈ rangeSet q₂ := h ▸ (mem_rangeSet q₁ q₁.right).mpr ⟨q₁.le, le_refl _⟩
    have hr2 : q₂.right ∈ rangeSet q₁ := h.symm ▸ (mem_rangeSet q₂ q₂.right).mpr ⟨q₂.le, le_refl _⟩
    rw [mem_rangeSet] at hl1 hl2 hr1 hr2
    exact Range.ext (le_antisymm hl2.1 hl1.1) (le_antisymm hr1.2 hr2.2)
  · rintro rfl; rfl

theorem rangeSet_singleton {n : ℕ} (j : Fin n) : rangeSet (Range.singleton j) = {j} := by
  ext k
  rw [mem_rangeSet, Finset.mem_singleton, Range.singleton_left, Range.singleton_right]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h ▸ ⟨le_refl _, le_refl _⟩⟩

private theorem range_mul_idem_of_union {n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hidem : IsIdempotentCon c) {q₁ q₂ q : Range n}
    (hu : rangeSet q₁ ∪ rangeSet q₂ = rangeSet q)
    (hleL : q₁.left ≤ q₂.left) (hleR : q₁.right ≤ q₂.right) :
    c (q₁.word * q₂.word) q.word := by
  have hm : IsMatched (rangeSet q₁) (rangeSet q₂) := by
    intro x hx y hy hyx
    rw [mem_rangeSet] at hx hy
    rw [mem_rangeSet, mem_rangeSet]
    exact ⟨⟨le_trans hleL hy.1, le_trans (le_of_lt hyx) hx.2⟩,
      ⟨le_trans hy.1 (le_of_lt hyx), le_trans hx.2 hleR⟩⟩
  rw [range_word_eq_incWord q₁, range_word_eq_incWord q₂, range_word_eq_incWord q]
  have hu' : (Finset.univ.filter fun j : Fin n ↦ q₁.left ≤ j ∧ j ≤ q₁.right) ∪
      (Finset.univ.filter fun j : Fin n ↦ q₂.left ≤ j ∧ j ≤ q₂.right) =
      Finset.univ.filter fun j : Fin n ↦ q.left ≤ j ∧ j ≤ q.right := hu
  have h1 := incWord_mul_idem hidem (rangeFilter_nonempty q₁) (rangeFilter_nonempty q₂) hm
  rwa [incWord_congr hu' _ (rangeFilter_nonempty q)] at h1

/-- **Lemma 4.17 (Step 1)**: Any range circuit over `X_sym` can be reconstructed without increasing
size into a range circuit over any idempotent congruence `c` computing the exact same ranges. -/
theorem lemma_4_17_range_to_idem {m n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hidem : IsIdempotentCon c)
    (rc : BinSemigroupCircuit n m) (hrc : IsRangeCircuit (symCon n) rc) :
    ∃ rc' : BinSemigroupCircuit n m,
      rc'.size ≤ rc.size ∧
      IsRangeCircuit c rc' ∧
      ∀ (i : Fin m) (q : Range n),
        symCon n (progWireWord rc.program (rc.outputs i)) q.word →
        c (progWireWord rc'.program (rc'.outputs i)) q.word := by
  have hprog : ∀ {s : ℕ} (p : Program semigroupBinarySig n s),
      IsRangeProg (symCon n) p →
      ∃ (s' : ℕ) (p' : Program semigroupBinarySig n s') (f : Wire n s → Wire n s'),
        s' ≤ s ∧
        IsRangeProg c p' ∧
        ∀ (w : Wire n s) (q : Range n),
          symCon n (progWireWord p w) q.word → c (progWireWord p' (f w)) q.word := by
    intro s p
    induction p with
    | empty =>
      intro _
      refine ⟨0, .empty, id, le_refl 0, fun w ↦ ?_, fun w q hq ↦ ?_⟩
      · cases w with
        | input j =>
          exact ⟨Range.singleton j,
            by rw [progWireWord_input, range_word_singleton]; exact c.refl _⟩
        | gate g => exact g.elim0
      · cases w with
        | gate g => exact g.elim0
        | input j =>
          rw [symCon_iff, progWireWord_input, wordVars_of, wordVars_range_word,
            ← rangeSet_singleton j, rangeSet_eq_iff] at hq
          rw [← hq, id, progWireWord_input, range_word_singleton]
          exact c.refl _
    | @gate s p l ih =>
      intro hrp
      cases l with
      | mk op wires =>
        cases op
        have hrp_p : IsRangeProg (symCon n) p := by
          intro w
          obtain ⟨q, hq⟩ := hrp w.castSucc
          exact ⟨q, by rwa [progWireWord_gate_castSucc] at hq⟩
        obtain ⟨s', p', f, hs', hrp', hsim⟩ := ih hrp_p
        obtain ⟨q₁, hq₁⟩ := hrp_p (wires 0)
        obtain ⟨q₂, hq₂⟩ := hrp_p (wires 1)
        obtain ⟨q, hq⟩ := hrp (.gate (Fin.last s))
        have hq_u : rangeSet q₁ ∪ rangeSet q₂ = rangeSet q := by
          rw [symCon_iff, progWireWord_gate_last, wordVars_mul, wordVars_range_word] at hq
          rw [symCon_iff, wordVars_range_word] at hq₁ hq₂
          rw [← hq₁, ← hq₂, hq]
        have hf1 : c (progWireWord p' (f (wires 0))) q₁.word := hsim (wires 0) q₁ hq₁
        have hf2 : c (progWireWord p' (f (wires 1))) q₂.word := hsim (wires 1) q₂ hq₂
        have huniq : ∀ q' : Range n,
            symCon n (progWireWord (p.gate ⟨.mul, wires⟩) (.gate (Fin.last s))) q'.word →
            q' = q := by
          intro q' hq'
          have hveq : rangeSet q' = rangeSet q := by
            rw [symCon_iff, wordVars_range_word] at hq hq'
            exact hq'.symm.trans hq
          exact (rangeSet_eq_iff q' q).mp hveq
        have hkeep : ∀ (u : Wire n s'), c (progWireWord p' u) q.word →
            ∃ (s'' : ℕ) (p'' : Program semigroupBinarySig n s'')
              (f' : Wire n (s + 1) → Wire n s''),
              s'' ≤ s + 1 ∧ IsRangeProg c p'' ∧
              ∀ (w : Wire n (s + 1)) (q' : Range n),
                symCon n (progWireWord (p.gate ⟨.mul, wires⟩) w) q'.word →
                c (progWireWord p'' (f' w)) q'.word := by
          intro u hu
          let f' : Wire n (s + 1) → Wire n s'
            | .input j => f (.input j)
            | .gate g => Fin.lastCases u (fun g' ↦ f (.gate g')) g
          refine ⟨s', p', f', by omega, hrp', fun w q' hq' ↦ ?_⟩
          cases w with
          | input j =>
            have h' : symCon n (progWireWord p (.input j)) q'.word := by
              simpa [progWireWord_input] using hq'
            exact hsim (.input j) q' h'
          | gate g =>
            refine Fin.lastCases ?_ ?_ g hq'
            · intro hq'
              rw [huniq q' hq']
              dsimp only [f']
              simp only [Fin.lastCases_last]
              exact hu
            · intro g' hq'
              change symCon n (progWireWord (p.gate ⟨.mul, wires⟩) (Wire.gate g').castSucc)
                q'.word at hq'
              rw [progWireWord_gate_castSucc] at hq'
              dsimp only [f']
              simp only [Fin.lastCases_castSucc]
              exact hsim (.gate g') q' hq'
        have hadd : ∀ (u₁ u₂ : Wire n s'),
            c (progWireWord p' u₁ * progWireWord p' u₂) q.word →
            ∃ (s'' : ℕ) (p'' : Program semigroupBinarySig n s'')
              (f' : Wire n (s + 1) → Wire n s''),
              s'' ≤ s + 1 ∧ IsRangeProg c p'' ∧
              ∀ (w : Wire n (s + 1)) (q' : Range n),
                symCon n (progWireWord (p.gate ⟨.mul, wires⟩) w) q'.word →
                c (progWireWord p'' (f' w)) q'.word := by
          intro u₁ u₂ hu
          let newWires : Fin 2 → Wire n s' := fun i ↦ if i.val = 0 then u₁ else u₂
          let newLine : Line semigroupBinarySig n s' := ⟨.mul, newWires⟩
          let f' : Wire n (s + 1) → Wire n (s' + 1)
            | .input j => (f (.input j)).castSucc
            | .gate g => Fin.lastCases (.gate (Fin.last s')) (fun g' ↦ (f (.gate g')).castSucc) g
          refine ⟨s' + 1, p'.gate newLine, f', by omega, fun u ↦ ?_, fun w q' hq' ↦ ?_⟩
          · cases u with
            | input j =>
              exact ⟨Range.singleton j,
                by rw [progWireWord_input, range_word_singleton]; exact c.refl _⟩
            | gate g =>
              refine Fin.lastCases ?_ ?_ g
              · exact ⟨q, by rw [progWireWord_gate_last p' newWires]; exact hu⟩
              · intro g'
                obtain ⟨q0, hq0⟩ := hrp' (.gate g')
                refine ⟨q0, ?_⟩
                change c (progWireWord (p'.gate newLine) (Wire.gate g').castSucc) q0.word
                rwa [progWireWord_gate_castSucc]
          · cases w with
            | input j =>
              have h' : symCon n (progWireWord p (.input j)) q'.word := by
                simpa [progWireWord_input] using hq'
              dsimp only [f']
              rw [progWireWord_gate_castSucc]
              exact hsim (.input j) q' h'
            | gate g =>
              refine Fin.lastCases ?_ ?_ g hq'
              · intro hq'
                rw [huniq q' hq']
                dsimp only [f']
                simp only [Fin.lastCases_last]
                rw [progWireWord_gate_last p' newWires]
                exact hu
              · intro g' hq'
                change symCon n (progWireWord (p.gate ⟨.mul, wires⟩) (Wire.gate g').castSucc)
                  q'.word at hq'
                rw [progWireWord_gate_castSucc] at hq'
                dsimp only [f']
                simp only [Fin.lastCases_castSucc]
                rw [progWireWord_gate_castSucc]
                exact hsim (.gate g') q' hq'
        by_cases h1 : q₁ = q
        · exact hkeep (f (wires 0)) (h1 ▸ hf1)
        · by_cases h2 : q₂ = q
          · exact hkeep (f (wires 1)) (h2 ▸ hf2)
          · have hl1 : q.left ≤ q₁.left := by
              have hm : q₁.left ∈ rangeSet q :=
                hq_u ▸ Finset.mem_union_left _ ((mem_rangeSet q₁ q₁.left).mpr ⟨le_refl _, q₁.le⟩)
              exact ((mem_rangeSet q _).mp hm).1
            have hr1 : q₁.right ≤ q.right := by
              have hm : q₁.right ∈ rangeSet q :=
                hq_u ▸ Finset.mem_union_left _ ((mem_rangeSet q₁ q₁.right).mpr ⟨q₁.le, le_refl _⟩)
              exact ((mem_rangeSet q _).mp hm).2
            have hl2 : q.left ≤ q₂.left := by
              have hm : q₂.left ∈ rangeSet q :=
                hq_u ▸ Finset.mem_union_right _ ((mem_rangeSet q₂ q₂.left).mpr ⟨le_refl _, q₂.le⟩)
              exact ((mem_rangeSet q _).mp hm).1
            have hr2 : q₂.right ≤ q.right := by
              have hm : q₂.right ∈ rangeSet q :=
                hq_u ▸ Finset.mem_union_right _ ((mem_rangeSet q₂ q₂.right).mpr ⟨q₂.le, le_refl _⟩)
              exact ((mem_rangeSet q _).mp hm).2
            have hl_eq : q₁.left = q.left ∨ q₂.left = q.left := by
              have hm : q.left ∈ rangeSet q₁ ∪ rangeSet q₂ :=
                hq_u.symm ▸ (mem_rangeSet q q.left).mpr ⟨le_refl _, q.le⟩
              rcases Finset.mem_union.mp hm with h | h
              · exact Or.inl (le_antisymm ((mem_rangeSet q₁ _).mp h).1 hl1)
              · exact Or.inr (le_antisymm ((mem_rangeSet q₂ _).mp h).1 hl2)
            have hr_eq : q₁.right = q.right ∨ q₂.right = q.right := by
              have hm : q.right ∈ rangeSet q₁ ∪ rangeSet q₂ :=
                hq_u.symm ▸ (mem_rangeSet q q.right).mpr ⟨q.le, le_refl _⟩
              rcases Finset.mem_union.mp hm with h | h
              · exact Or.inl (le_antisymm hr1 ((mem_rangeSet q₁ _).mp h).2)
              · exact Or.inr (le_antisymm hr2 ((mem_rangeSet q₂ _).mp h).2)
            rcases hl_eq with hl1e | hl2e
            · rcases hr_eq with hr1e | hr2e
              · exact absurd (Range.ext hl1e hr1e) h1
              · refine hadd (f (wires 0)) (f (wires 1))
                  (c.trans (c.mul hf1 hf2) (range_mul_idem_of_union hidem hq_u ?_ ?_))
                · rw [hl1e]; exact hl2
                · rw [hr2e]; exact hr1
            · rcases hr_eq with hr1e | hr2e
              · refine hadd (f (wires 1)) (f (wires 0))
                  (c.trans (c.mul hf2 hf1) (range_mul_idem_of_union hidem
                    (by rw [Finset.union_comm]; exact hq_u) ?_ ?_))
                · rw [hl2e]; exact hl1
                · rw [hr1e]; exact hr2
              · exact absurd (Range.ext hl2e hr2e) h2
  obtain ⟨s', p', f, hs', hrp', hsim⟩ := hprog rc.program hrc
  refine ⟨{ size := s', program := p', outputs := fun i ↦ f (rc.outputs i) }, hs', hrp', ?_⟩
  intro i q hq
  exact hsim (rc.outputs i) q hq

/-! ## Symmetric Circuit Model `SymCircuit` over `(Finset (Fin n), ∪)` -/

/-- Lift a wire `Fin n ⊕ Fin k` to `Fin n ⊕ Fin s` for `k ≤ s`. -/
@[expose] def liftSum {n k s : ℕ} (h : k ≤ s) : Fin n ⊕ Fin k → Fin n ⊕ Fin s
  | .inl j => .inl j
  | .inr g => .inr ⟨g.val, lt_of_lt_of_le g.isLt h⟩

theorem liftSum_inl {n k s : ℕ} (h : k ≤ s) (j : Fin n) :
    liftSum h (.inl j : Fin n ⊕ Fin k) = .inl j := rfl

theorem liftSum_inr {n k s : ℕ} (h : k ≤ s) (g : Fin k) :
    liftSum (n := n) h (.inr g) = .inr ⟨g.val, lt_of_lt_of_le g.isLt h⟩ := rfl

theorem liftSum_liftSum {n k₁ k₂ k₃ : ℕ} (h₁ : k₁ ≤ k₂) (h₂ : k₂ ≤ k₃) (w : Fin n ⊕ Fin k₁) :
    liftSum h₂ (liftSum h₁ w) = liftSum (le_trans h₁ h₂) w := by
  cases w <;> rfl

/-- Clean DAG representation of a binary circuit over `(Finset (Fin n), ∪)` (`X_sym`). -/
@[ext]
structure SymCircuit (n m : ℕ) where
  /-- Number of internal union gates. -/
  size : ℕ
  /-- Left input wire of gate `g : Fin size`. -/
  leftIn : (g : Fin size) → Fin n ⊕ Fin g.val
  /-- Right input wire of gate `g : Fin size`. -/
  rightIn : (g : Fin size) → Fin n ⊕ Fin g.val
  /-- Output wires. -/
  outs : Fin m → Fin n ⊕ Fin size

namespace SymCircuit

/-- Set of input variables computed by gate `k` of a symmetric union circuit `C`. -/
def evalGate {n m : ℕ} (C : SymCircuit n m) : (k : ℕ) → k < C.size → Finset (Fin n)
  | k, hk =>
    let g : Fin C.size := ⟨k, hk⟩
    let evalIn : Fin n ⊕ Fin k → Finset (Fin n)
      | .inl j => {j}
      | .inr p => evalGate C p.val (lt_trans p.isLt hk)
    evalIn (C.leftIn g) ∪ evalIn (C.rightIn g)

/-- Set of input variables computed by wire `w` of a symmetric union circuit `C`. -/
@[expose] def evalWire {n m : ℕ} (C : SymCircuit n m) : Fin n ⊕ Fin C.size → Finset (Fin n)
  | .inl j => {j}
  | .inr g => C.evalGate g.val g.isLt

theorem evalWire_inl {n m : ℕ} (C : SymCircuit n m) (j : Fin n) :
    C.evalWire (.inl j) = {j} := rfl

theorem evalWire_inr {n m : ℕ} (C : SymCircuit n m) (g : Fin C.size) :
    C.evalWire (.inr g) = C.evalGate g.val g.isLt := rfl

theorem evalGate_eq {n m : ℕ} (C : SymCircuit n m) (g : Fin C.size) :
    C.evalGate g.val g.isLt =
      C.evalWire (liftSum (le_of_lt g.isLt) (C.leftIn g)) ∪
        C.evalWire (liftSum (le_of_lt g.isLt) (C.rightIn g)) := by
  rw [evalGate]
  congr 1
  · cases C.leftIn g <;> rfl
  · cases C.rightIn g <;> rfl

theorem evalGate_nonempty {n m : ℕ} (C : SymCircuit n m) :
    ∀ (k : ℕ) (hk : k < C.size), (C.evalGate k hk).Nonempty
  | k, hk => by
    rw [evalGate_eq C ⟨k, hk⟩]
    cases hl : C.leftIn ⟨k, hk⟩ with
    | inl j => exact (Finset.singleton_nonempty j).mono Finset.subset_union_left
    | inr p => exact (evalGate_nonempty C p.val (lt_trans p.isLt hk)).mono Finset.subset_union_left

theorem evalWire_nonempty {n m : ℕ} (C : SymCircuit n m) (w : Fin n ⊕ Fin C.size) :
    (C.evalWire w).Nonempty := by
  cases w with
  | inl j => exact Finset.singleton_nonempty j
  | inr g => exact C.evalGate_nonempty g.val g.isLt

/-- Convert a `Cslib.Circuits.Wire` to a sum `Fin n ⊕ Fin s`. -/
@[expose] def wireToSum {n s : ℕ} : Wire n s → Fin n ⊕ Fin s
  | .input j => .inl j
  | .gate g => .inr g

/-- Convert a sum `Fin n ⊕ Fin s` to a `Cslib.Circuits.Wire`. -/
@[expose] def sumToWire {n s : ℕ} : Fin n ⊕ Fin s → Wire n s
  | .inl j => .input j
  | .inr g => .gate g

/-- Extract the underlying symmetric union circuit from a binary semigroup circuit. -/
@[expose] def ofBinCircuit {n m : ℕ} (circ : BinSemigroupCircuit n m) : SymCircuit n m where
  size := circ.size
  leftIn g := wireToSum (progGateLeft circ.program g)
  rightIn g := wireToSum (progGateRight circ.program g)
  outs i := wireToSum (circ.outputs i)

theorem ofBinCircuit_evalWire {n m : ℕ} (circ : BinSemigroupCircuit n m) :
    ∀ (w : Wire n circ.size),
      (ofBinCircuit circ).evalWire (wireToSum w) = wordVars (progWireWord circ.program w) := by
  have hgate : ∀ (k : ℕ) (hk : k < circ.size),
      (ofBinCircuit circ).evalGate k hk = wordVars (progWireWord circ.program (.gate ⟨k, hk⟩)) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      let g : Fin circ.size := ⟨k, hk⟩
      rw [evalGate_eq (ofBinCircuit circ) g, progWireWord_gate circ.program g, wordVars_mul]
      have hconv : ∀ (u : Wire n k),
          (ofBinCircuit circ).evalWire (liftSum (le_of_lt hk) (wireToSum u)) =
            wordVars (progWireWord circ.program (liftWire (le_of_lt hk) u)) := by
        intro u
        cases u with
        | input j =>
          simp only [wireToSum, liftSum_inl, evalWire_inl, liftWire_input, progWireWord_input,
            wordVars_of]
        | gate p =>
          change (ofBinCircuit circ).evalGate p.val (lt_trans p.isLt hk) = _
          exact ih p.val p.isLt (lt_trans p.isLt hk)
      exact congrArg₂ (· ∪ ·) (hconv (progGateLeft circ.program g))
        (hconv (progGateRight circ.program g))
  intro w
  cases w with
  | input j => simp [wireToSum, evalWire, progWireWord_input, wordVars_of]
  | gate g => exact hgate g.val g.isLt

/-- Prefix of the binary semigroup program induced by the first `k` gates of `C`. -/
def toBinProg {n m : ℕ} (C : SymCircuit n m) :
    (k : ℕ) → k ≤ C.size → Program semigroupBinarySig n k
  | 0, _ => .empty
  | k + 1, hk =>
    let g : Fin C.size := ⟨k, hk⟩
    (toBinProg C k (by omega)).gate
      ⟨.mul, fun i ↦ if i.val = 0 then sumToWire (C.leftIn g) else sumToWire (C.rightIn g)⟩

theorem toBinProg_wordVars {n m : ℕ} (C : SymCircuit n m) :
    ∀ (k : ℕ) (hk : k ≤ C.size) (w : Fin n ⊕ Fin k),
      wordVars (progWireWord (C.toBinProg k hk) (sumToWire w)) =
        C.evalWire (liftSum hk w)
  | 0, _, .inl j => by simp [sumToWire, progWireWord_input, wordVars_of, liftSum, evalWire]
  | 0, _, .inr g => g.elim0
  | k + 1, hk, .inl j => by simp [sumToWire, progWireWord_input, wordVars_of, liftSum, evalWire]
  | k + 1, hk, .inr g => by
    refine Fin.lastCases ?_ ?_ g
    · dsimp only [toBinProg]
      change wordVars (progWireWord _ (Wire.gate (Fin.last k))) = _
      rw [progWireWord_gate_last, wordVars_mul]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
      rw [toBinProg_wordVars C k (by omega) (C.leftIn ⟨k, hk⟩),
        toBinProg_wordVars C k (by omega) (C.rightIn ⟨k, hk⟩)]
      exact (C.evalGate_eq ⟨k, hk⟩).symm
    · intro g'
      dsimp only [toBinProg, sumToWire]
      change wordVars (progWireWord _ (Wire.gate g').castSucc) = _
      rw [progWireWord_gate_castSucc]
      exact toBinProg_wordVars C k (by omega) (.inr g')

/-- Convert a symmetric union circuit back into a binary semigroup circuit of the same size. -/
@[expose] def toBinCircuit {n m : ℕ} (C : SymCircuit n m) : BinSemigroupCircuit n m where
  size := C.size
  program := C.toBinProg C.size (le_refl _)
  outputs i := sumToWire (C.outs i)

theorem toBinCircuit_wordVars {n m : ℕ} (C : SymCircuit n m) (w : Fin n ⊕ Fin C.size) :
    wordVars (progWireWord C.toBinCircuit.program (sumToWire w)) = C.evalWire w := by
  have h := C.toBinProg_wordVars C.size (le_refl _) w
  have hlift : liftSum (le_refl C.size) w = w := by cases w <;> rfl
  rwa [hlift] at h

/-! ### Range Sets, Gaps, and Lexicographic Semi-Invariant -/

/-- A subset `S : Finset (Fin n)` is a contiguous nonempty range. -/
@[expose] def isRangeSet {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∃ q : Range n, S = rangeSet q

theorem isRangeSet_iff {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    isRangeSet S ↔ ∀ x : Fin n, S.min' hS ≤ x → x ≤ S.max' hS → x ∈ S := by
  constructor
  · rintro ⟨q, hSq⟩ x hl hr
    have hmin : q.left ≤ S.min' hS := by
      have hm : S.min' hS ∈ rangeSet q := hSq ▸ Finset.min'_mem S hS
      exact ((mem_rangeSet q _).mp hm).1
    have hmax : S.max' hS ≤ q.right := by
      have hm : S.max' hS ∈ rangeSet q := hSq ▸ Finset.max'_mem S hS
      exact ((mem_rangeSet q _).mp hm).2
    rw [hSq]
    exact (mem_rangeSet q x).mpr ⟨le_trans hmin hl, le_trans hr hmax⟩
  · intro h
    refine ⟨⟨S.min' hS, S.max' hS, Finset.min'_le S _ (Finset.max'_mem S hS)⟩, ?_⟩
    ext x
    rw [mem_rangeSet]
    exact ⟨fun hx ↦ ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩,
      fun ⟨hl, hr⟩ ↦ h x hl hr⟩

theorem isRangeSet_singleton {n : ℕ} (j : Fin n) : isRangeSet ({j} : Finset (Fin n)) :=
  ⟨Range.singleton j, (rangeSet_singleton j).symm⟩

/-- Leftmost (minimum) index in a nonempty variable set `S`. -/
@[expose] def sLeft {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) : ℕ :=
  (S.min' hS).val

/-- Rightmost (maximum) index in a nonempty variable set `S`. -/
@[expose] def sRight {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) : ℕ :=
  (S.max' hS).val

/-- Set of gap indices strictly between `min' S` and `max' S` that are missing from `S`. -/
def gapSet {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ S.min' hS ≤ x ∧ x ≤ S.max' hS ∧ x ∉ S

theorem gapSet_nonempty {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (hnr : ¬ isRangeSet S) : (gapSet S hS).Nonempty := by
  by_contra he
  rw [Finset.not_nonempty_iff_eq_empty] at he
  apply hnr
  rw [isRangeSet_iff hS]
  intro x hl hr
  by_contra hnot
  have : x ∈ gapSet S hS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hr, hnot⟩
  rw [he] at this; exact Finset.notMem_empty x this

/-- Smallest gap index of `S`, or `n` if `S` is a contiguous range. -/
def sGap {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) : ℕ :=
  if h : (gapSet S hS).Nonempty then ((gapSet S hS).min' h).val else n

theorem sGap_le {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) : sGap S hS ≤ n := by
  dsimp only [sGap]; split_ifs with h
  · exact le_of_lt ((gapSet S hS).min' h).isLt
  · exact le_refl n

theorem sGap_spec {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) (hnr : ¬ isRangeSet S) :
    ∃ (hlt : sGap S hS < n),
      sLeft S hS < sGap S hS ∧
      sGap S hS < sRight S hS ∧
      (⟨sGap S hS, hlt⟩ : Fin n) ∉ S ∧
      (∀ x : Fin n, S.min' hS ≤ x → x.val < sGap S hS → x ∈ S) := by
  have hne := gapSet_nonempty hS hnr
  let g := (gapSet S hS).min' hne
  have hg_eq : sGap S hS = g.val := by simp [sGap, hne, g]
  have hg_mem := (Finset.mem_filter.mp (Finset.min'_mem (gapSet S hS) hne)).2
  refine ⟨hg_eq ▸ g.isLt, ?_, ?_, ?_, ?_⟩
  · rw [hg_eq]; dsimp only [sLeft]
    exact lt_of_le_of_ne hg_mem.1 (fun h ↦ by
      have h1 : S.min' hS = (gapSet S hS).min' hne := Fin.ext h
      exact hg_mem.2.2 (by rw [← h1]; exact Finset.min'_mem S hS))
  · rw [hg_eq]; dsimp only [sRight]
    exact lt_of_le_of_ne hg_mem.2.1 (fun h ↦ by
      have h1 : (gapSet S hS).min' hne = S.max' hS := Fin.ext h
      exact hg_mem.2.2 (by rw [h1]; exact Finset.max'_mem S hS))
  · have h1 : (⟨sGap S hS, hg_eq ▸ g.isLt⟩ : Fin n) = g := Fin.ext hg_eq
    rw [h1]; exact hg_mem.2.2
  · intro x hl hx
    by_contra hnot
    have hxr : x ≤ S.max' hS := by
      have : x.val < g.val := hg_eq ▸ hx
      have : g.val ≤ (S.max' hS).val := hg_mem.2.1
      change x.val ≤ (S.max' hS).val; omega
    have hin : x ∈ gapSet S hS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hxr, hnot⟩
    have hle := Finset.min'_le (gapSet S hS) x hin
    change g.val ≤ x.val at hle
    omega

theorem sGap_le_of_gap {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    {b : Fin n} (hbl : S.min' hS ≤ b) (hbr : b ≤ S.max' hS) (hb : b ∉ S) :
    ¬ isRangeSet S ∧ sGap S hS ≤ b.val := by
  have hin : b ∈ gapSet S hS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbl, hbr, hb⟩
  have hne : (gapSet S hS).Nonempty := ⟨b, hin⟩
  refine ⟨fun h ↦ hb ((isRangeSet_iff hS).mp h b hbl hbr), ?_⟩
  simp only [sGap, hne, ↓reduceDIte]
  exact Finset.min'_le (gapSet S hS) b hin

theorem sLeft_le_of_subset {n : ℕ} {S₁ S₂ : Finset (Fin n)} (h₁ : S₁.Nonempty)
    (h₂ : S₂.Nonempty) (hsub : S₁ ⊆ S₂) : sLeft S₂ h₂ ≤ sLeft S₁ h₁ :=
  Finset.min'_le S₂ _ (hsub (Finset.min'_mem S₁ h₁))

theorem sRight_le_of_subset {n : ℕ} {S₁ S₂ : Finset (Fin n)} (h₁ : S₁.Nonempty)
    (h₂ : S₂.Nonempty) (hsub : S₁ ⊆ S₂) : sRight S₁ h₁ ≤ sRight S₂ h₂ :=
  Finset.le_max' S₂ _ (hsub (Finset.max'_mem S₁ h₁))

theorem sLeft_union {n : ℕ} {S₁ S₂ : Finset (Fin n)} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    sLeft (S₁ ∪ S₂) (h₁.mono Finset.subset_union_left) = min (sLeft S₁ h₁) (sLeft S₂ h₂) := by
  apply le_antisymm
  · exact le_min (sLeft_le_of_subset h₁ _ Finset.subset_union_left)
      (sLeft_le_of_subset h₂ _ Finset.subset_union_right)
  · have hm := Finset.min'_mem (S₁ ∪ S₂) (h₁.mono Finset.subset_union_left)
    rcases Finset.mem_union.mp hm with hm1 | hm2
    · exact le_trans (min_le_left _ _) (Finset.min'_le S₁ _ hm1)
    · exact le_trans (min_le_right _ _) (Finset.min'_le S₂ _ hm2)

theorem sRight_union {n : ℕ} {S₁ S₂ : Finset (Fin n)} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    sRight (S₁ ∪ S₂) (h₁.mono Finset.subset_union_left) =
      max (sRight S₁ h₁) (sRight S₂ h₂) := by
  apply le_antisymm
  · have hm := Finset.max'_mem (S₁ ∪ S₂) (h₁.mono Finset.subset_union_left)
    rcases Finset.mem_union.mp hm with hm1 | hm2
    · exact le_trans (Finset.le_max' S₁ _ hm1) (le_max_left _ _)
    · exact le_trans (Finset.le_max' S₂ _ hm2) (le_max_right _ _)
  · exact max_le (sRight_le_of_subset h₁ _ Finset.subset_union_left)
      (sRight_le_of_subset h₂ _ Finset.subset_union_right)

/-- Number of input wires of gate `h` that connect to gate `g` (`0`, `1`, or `2`). -/
@[expose] def usesGate {n m : ℕ} (C : SymCircuit n m) (h g : Fin C.size) : ℕ :=
  (if liftSum (le_of_lt h.isLt) (C.leftIn h) = .inr g then 1 else 0) +
    (if liftSum (le_of_lt h.isLt) (C.rightIn h) = .inr g then 1 else 0)

theorem usesGate_eq {n m : ℕ} (C : SymCircuit n m) (h g : Fin C.size) :
    C.usesGate h g =
      (if liftSum (le_of_lt h.isLt) (C.leftIn h) = .inr g then 1 else 0) +
        (if liftSum (le_of_lt h.isLt) (C.rightIn h) = .inr g then 1 else 0) := rfl

/-- Out-degree of gate `g` within the internal gates of `C`. -/
@[expose] def outDeg {n m : ℕ} (C : SymCircuit n m) (g : Fin C.size) : ℕ :=
  ∑ h : Fin C.size, C.usesGate h g

theorem outDeg_le {n m : ℕ} (C : SymCircuit n m) (g : Fin C.size) :
    C.outDeg g ≤ 2 * C.size := by
  calc
    C.outDeg g ≤ ∑ _ : Fin C.size, 2 := Finset.sum_le_sum fun h _ ↦ by
      dsimp only [usesGate]; split_ifs <;> omega
    _ = 2 * C.size := by simp [mul_comm]

/-- Single-`ℕ` lexicographic score encoding `(left(g), gap(g), num(g), 2*s - outDeg(g))`. -/
def gateScore {n m : ℕ} (C : SymCircuit n m) (g : Fin C.size) : ℕ :=
  let s := C.size
  let M₁ := 2 * s + 1
  let M₂ := (s + 1) * M₁
  let M₃ := (n + 1) * M₂
  let hne := C.evalGate_nonempty g.val g.isLt
  sLeft (C.evalGate g.val g.isLt) hne * M₃ +
    sGap (C.evalGate g.val g.isLt) hne * M₂ +
    g.val * M₁ + (2 * s - C.outDeg g)

/-- Strict upper bound on `gateScore` for any circuit with `n` inputs and `s` gates. -/
@[expose] def scoreBound (n s : ℕ) : ℕ :=
  (n + 1) * ((n + 1) * ((s + 1) * (2 * s + 1)))

theorem gateScore_lt {n m : ℕ} (C : SymCircuit n m) (g : Fin C.size) :
    C.gateScore g < scoreBound n C.size := by
  dsimp only [gateScore, scoreBound]
  let M₁ := 2 * C.size + 1
  let M₂ := (C.size + 1) * M₁
  let M₃ := (n + 1) * M₂
  have hne := C.evalGate_nonempty g.val g.isLt
  have hL : sLeft (C.evalGate g.val g.isLt) hne ≤ n :=
    le_of_lt ((C.evalGate g.val g.isLt).min' hne).isLt
  have hG : sGap (C.evalGate g.val g.isLt) hne ≤ n := sGap_le _ hne
  have hN : g.val ≤ C.size := le_of_lt g.isLt
  have hO : 2 * C.size - C.outDeg g < M₁ := by dsimp only [M₁]; omega
  have h1 : g.val * M₁ + (2 * C.size - C.outDeg g) < M₂ := by
    calc
      g.val * M₁ + (2 * C.size - C.outDeg g) < g.val * M₁ + M₁ := by omega
      _ = (g.val + 1) * M₁ := by ring
      _ ≤ (C.size + 1) * M₁ := Nat.mul_le_mul_right M₁ (by omega)
  have h2 : sGap (C.evalGate g.val g.isLt) hne * M₂ +
      (g.val * M₁ + (2 * C.size - C.outDeg g)) < M₃ := by
    calc
      sGap (C.evalGate g.val g.isLt) hne * M₂ + (g.val * M₁ + (2 * C.size - C.outDeg g))
        < sGap (C.evalGate g.val g.isLt) hne * M₂ + M₂ := by omega
      _ = (sGap (C.evalGate g.val g.isLt) hne + 1) * M₂ := by ring
      _ ≤ (n + 1) * M₂ := Nat.mul_le_mul_right M₂ (by omega)
  change sLeft (C.evalGate g.val g.isLt) hne * M₃ + sGap (C.evalGate g.val g.isLt) hne * M₂ +
      g.val * M₁ + (2 * C.size - C.outDeg g) < (n + 1) * M₃
  calc
    sLeft (C.evalGate g.val g.isLt) hne * M₃ + sGap (C.evalGate g.val g.isLt) hne * M₂ +
        g.val * M₁ + (2 * C.size - C.outDeg g)
      = sLeft (C.evalGate g.val g.isLt) hne * M₃ +
        (sGap (C.evalGate g.val g.isLt) hne * M₂ +
          (g.val * M₁ + (2 * C.size - C.outDeg g))) := by ring
    _ < sLeft (C.evalGate g.val g.isLt) hne * M₃ + M₃ := by omega
    _ = (sLeft (C.evalGate g.val g.isLt) hne + 1) * M₃ := by ring
    _ ≤ (n + 1) * M₃ := Nat.mul_le_mul_right M₃ (by omega)

theorem lex4_lt {n s l₁ g₁ u₁ o₁ l₂ g₂ u₂ o₂ : ℕ}
    (hg₁ : g₁ ≤ n) (hu₁ : u₁ ≤ s) (ho₁ : o₁ ≤ 2 * s)
    (h : l₁ < l₂ ∨ (l₁ = l₂ ∧ (g₁ < g₂ ∨ (g₁ = g₂ ∧ (u₁ < u₂ ∨ (u₁ = u₂ ∧ o₁ < o₂)))))) :
    let M₁ := 2 * s + 1
    let M₂ := (s + 1) * M₁
    let M₃ := (n + 1) * M₂
    l₁ * M₃ + g₁ * M₂ + u₁ * M₁ + o₁ < l₂ * M₃ + g₂ * M₂ + u₂ * M₁ + o₂ := by
  dsimp only
  set M₁ := 2 * s + 1
  set M₂ := (s + 1) * M₁
  set M₃ := (n + 1) * M₂
  have hlow2 : u₁ * M₁ + o₁ < M₂ := by
    calc
      u₁ * M₁ + o₁ < u₁ * M₁ + M₁ := by omega
      _ = (u₁ + 1) * M₁ := by ring
      _ ≤ (s + 1) * M₁ := Nat.mul_le_mul_right M₁ (by omega)
  have hlow3 : g₁ * M₂ + u₁ * M₁ + o₁ < M₃ := by
    calc
      g₁ * M₂ + u₁ * M₁ + o₁ = g₁ * M₂ + (u₁ * M₁ + o₁) := by ring
      _ < g₁ * M₂ + M₂ := by omega
      _ = (g₁ + 1) * M₂ := by ring
      _ ≤ (n + 1) * M₂ := Nat.mul_le_mul_right M₂ (by omega)
  rcases h with hl | ⟨rfl, hg | ⟨rfl, hu | ⟨rfl, ho⟩⟩⟩
  · calc
      l₁ * M₃ + g₁ * M₂ + u₁ * M₁ + o₁ = l₁ * M₃ + (g₁ * M₂ + u₁ * M₁ + o₁) := by ring
      _ < l₁ * M₃ + M₃ := by omega
      _ = (l₁ + 1) * M₃ := by ring
      _ ≤ l₂ * M₃ := Nat.mul_le_mul_right M₃ hl
      _ ≤ l₂ * M₃ + g₂ * M₂ + u₂ * M₁ + o₂ := by omega
  · calc
      l₁ * M₃ + g₁ * M₂ + u₁ * M₁ + o₁ = l₁ * M₃ + g₁ * M₂ + (u₁ * M₁ + o₁) := by ring
      _ < l₁ * M₃ + g₁ * M₂ + M₂ := by omega
      _ = l₁ * M₃ + (g₁ + 1) * M₂ := by ring
      _ ≤ l₁ * M₃ + g₂ * M₂ := Nat.add_le_add_left (Nat.mul_le_mul_right M₂ hg) _
      _ ≤ l₁ * M₃ + g₂ * M₂ + u₂ * M₁ + o₂ := by omega
  · calc
      l₁ * M₃ + g₁ * M₂ + u₁ * M₁ + o₁ < l₁ * M₃ + g₁ * M₂ + u₁ * M₁ + M₁ := by omega
      _ = l₁ * M₃ + g₁ * M₂ + (u₁ + 1) * M₁ := by ring
      _ ≤ l₁ * M₃ + g₁ * M₂ + u₂ * M₁ :=
        Nat.add_le_add_left (Nat.mul_le_mul_right M₁ hu) _
      _ ≤ l₁ * M₃ + g₁ * M₂ + u₂ * M₁ + o₂ := by omega
  · omega

theorem gateScore_lt_of_lex {n m : ℕ} {C₁ C₂ : SymCircuit n m} (hsz : C₁.size = C₂.size)
    (g₁ : Fin C₁.size) (g₂ : Fin C₂.size)
    (h : let h₁ := C₁.evalGate_nonempty g₁.val g₁.isLt
         let h₂ := C₂.evalGate_nonempty g₂.val g₂.isLt
         let l₁ := sLeft _ h₁; let l₂ := sLeft _ h₂
         let gp₁ := sGap _ h₁; let gp₂ := sGap _ h₂
         l₁ < l₂ ∨ (l₁ = l₂ ∧ (gp₁ < gp₂ ∨ (gp₁ = gp₂ ∧
           (g₁.val < g₂.val ∨ (g₁.val = g₂.val ∧ 2 * C₁.size - C₁.outDeg g₁ <
             2 * C₂.size - C₂.outDeg g₂)))))) :
    C₁.gateScore g₁ < C₂.gateScore g₂ := by
  dsimp only [gateScore]
  have heqR : ∀ a b c d,
      a * ((n + 1) * ((C₂.size + 1) * (2 * C₂.size + 1))) +
        b * ((C₂.size + 1) * (2 * C₂.size + 1)) + c * (2 * C₂.size + 1) + d =
      a * ((n + 1) * ((C₁.size + 1) * (2 * C₁.size + 1))) +
        b * ((C₁.size + 1) * (2 * C₁.size + 1)) + c * (2 * C₁.size + 1) + d := by
    intro a b c d; rw [hsz]
  rw [heqR]
  exact lex4_lt (sGap_le _ (C₁.evalGate_nonempty g₁.val g₁.isLt)) (le_of_lt g₁.isLt)
    (Nat.sub_le _ _) h

theorem lex_le_of_gateScore_le {n m : ℕ} (C : SymCircuit n m) (g₁ g₂ : Fin C.size)
    (hle : C.gateScore g₁ ≤ C.gateScore g₂) :
    let h₁ := C.evalGate_nonempty g₁.val g₁.isLt
    let h₂ := C.evalGate_nonempty g₂.val g₂.isLt
    sLeft _ h₁ ≤ sLeft _ h₂ ∧
    (sLeft _ h₁ = sLeft _ h₂ → sGap _ h₁ ≤ sGap _ h₂) ∧
    (sLeft _ h₁ = sLeft _ h₂ → sGap _ h₁ = sGap _ h₂ → g₁.val ≤ g₂.val) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · by_contra hgt
    have := gateScore_lt_of_lex (C₁ := C) (C₂ := C) rfl g₂ g₁ (Or.inl (not_le.mp hgt))
    omega
  · intro hl; by_contra hgt
    have := gateScore_lt_of_lex (C₁ := C) (C₂ := C) rfl g₂ g₁
      (Or.inr ⟨hl.symm, Or.inl (not_le.mp hgt)⟩)
    omega
  · intro hl hgp; by_contra hgt
    have := gateScore_lt_of_lex (C₁ := C) (C₂ := C) rfl g₂ g₁
      (Or.inr ⟨hl.symm, Or.inr ⟨hgp.symm, Or.inl (not_le.mp hgt)⟩⟩)
    omega

/-! ### Unified Gate Removal (Unused or Redundant Gate) -/

/-- Helper remapping an input wire `Fin n ⊕ Fin gOrig.val` after deleting gate `h₀`. -/
@[expose] def remapIn {n s : ℕ} (h₀ : Fin s) (repl : Fin n ⊕ Fin h₀.val) (k : ℕ) :
    Fin n ⊕ Fin (if k < h₀.val then k else k + 1) → Fin n ⊕ Fin k
  | .inl j => .inl j
  | .inr p =>
    if hlt : p.val < h₀.val then
      .inr ⟨p.val, by have hp := p.isLt; split_ifs at hp <;> omega⟩
    else if heq : p.val = h₀.val then
      match repl with
      | .inl j => .inl j
      | .inr r => .inr ⟨r.val, by have hp := p.isLt; have hr := r.isLt; split_ifs at hp <;> omega⟩
    else
      .inr ⟨p.val - 1, by have hp := p.isLt; split_ifs at hp <;> omega⟩

/-- Delete gate `h₀` from `C` (shrinking `size` by 1), redirecting any wire pointing to `h₀` to
`repl : Fin n ⊕ Fin h₀.val`. -/
@[expose] def removeGate {n m : ℕ} (C : SymCircuit n m) (h₀ : Fin C.size)
    (repl : Fin n ⊕ Fin h₀.val) : SymCircuit n m where
  size := C.size - 1
  leftIn g :=
    let kOrig := if g.val < h₀.val then g.val else g.val + 1
    have hkOrig : kOrig < C.size := by dsimp only [kOrig]; split_ifs <;> omega
    remapIn h₀ repl g.val (C.leftIn ⟨kOrig, hkOrig⟩)
  rightIn g :=
    let kOrig := if g.val < h₀.val then g.val else g.val + 1
    have hkOrig : kOrig < C.size := by dsimp only [kOrig]; split_ifs <;> omega
    remapIn h₀ repl g.val (C.rightIn ⟨kOrig, hkOrig⟩)
  outs i :=
    match C.outs i with
    | .inl j => .inl j
    | .inr g =>
      if hlt : g.val < h₀.val then .inr ⟨g.val, by omega⟩
      else if heq : g.val = h₀.val then
        match repl with
        | .inl j => .inl j
        | .inr r => .inr ⟨r.val, by omega⟩
      else .inr ⟨g.val - 1, by omega⟩

theorem removeGate_size {n m : ℕ} (C : SymCircuit n m) (h₀ : Fin C.size)
    (repl : Fin n ⊕ Fin h₀.val) : (C.removeGate h₀ repl).size = C.size - 1 :=
  rfl

theorem removeGate_eval {n m : ℕ} (C : SymCircuit n m) (h₀ : Fin C.size)
    (repl : Fin n ⊕ Fin h₀.val)
    (hgood : C.evalWire (liftSum (le_of_lt h₀.isLt) repl) = C.evalGate h₀.val h₀.isLt ∨
      (C.outDeg h₀ = 0 ∧ ∀ i, C.outs i ≠ .inr h₀)) :
    ∀ i : Fin m, (C.removeGate h₀ repl).evalWire ((C.removeGate h₀ repl).outs i) =
      C.evalWire (C.outs i) := by
  have hgate : ∀ (k : ℕ) (hk : k < C.size - 1),
      (C.removeGate h₀ repl).evalGate k hk =
        C.evalGate (if k < h₀.val then k else k + 1) (by split_ifs <;> omega) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      let kOrig := if k < h₀.val then k else k + 1
      have hkOrig : kOrig < C.size := by dsimp only [kOrig]; split_ifs <;> omega
      let gOrig : Fin C.size := ⟨kOrig, hkOrig⟩
      have hmap : ∀ (w : Fin n ⊕ Fin kOrig),
          (∀ (p : Fin kOrig), w = .inr p → p.val = h₀.val →
            C.evalWire (liftSum (le_of_lt h₀.isLt) repl) = C.evalGate h₀.val h₀.isLt) →
          (C.removeGate h₀ repl).evalWire
            (liftSum (le_of_lt hk) (remapIn h₀ repl k w)) =
            C.evalWire (liftSum (le_of_lt hkOrig) w) := by
        intro w hok
        cases w with
        | inl j => rfl
        | inr p =>
          have hp := p.isLt
          dsimp only [remapIn]
          by_cases hlt : p.val < h₀.val
          · simp only [hlt, ↓reduceDIte]
            have hp_lt : p.val < k := by dsimp only [kOrig] at hp; split_ifs at hp <;> omega
            change (C.removeGate h₀ repl).evalGate p.val _ = C.evalGate p.val _
            rw [ih p.val hp_lt (by omega)]
            simp only [hlt, ↓reduceIte]
          · by_cases heq : p.val = h₀.val
            · simp only [hlt, ↓reduceDIte]
              simp only [heq, ↓reduceDIte]
              have heq_val := hok p rfl heq
              have hEqG : C.evalWire (liftSum (le_of_lt hkOrig) (.inr p)) =
                  C.evalGate h₀.val h₀.isLt := by
                change C.evalGate p.val _ = C.evalGate h₀.val h₀.isLt
                congr 1
              rw [hEqG, ← heq_val]
              cases hrep : repl with
              | inl j => rfl
              | inr r =>
                have hr := r.isLt
                have hr_lt : r.val < k := by dsimp only [kOrig] at hp; split_ifs at hp <;> omega
                change (C.removeGate h₀ (.inr r)).evalGate r.val _ = C.evalGate r.val _
                rw [← hrep, ih r.val hr_lt (by omega)]
                simp only [r.isLt, ↓reduceIte]
            · simp only [hlt, ↓reduceDIte]
              simp only [heq, ↓reduceDIte]
              have hp1_lt : p.val - 1 < k := by dsimp only [kOrig] at hp; split_ifs at hp <;> omega
              have hnotlt : ¬ p.val - 1 < h₀.val := by omega
              change (C.removeGate h₀ repl).evalGate (p.val - 1) _ = C.evalGate p.val _
              rw [ih (p.val - 1) hp1_lt (by omega)]
              simp only [hnotlt, ↓reduceIte]
              congr 1; omega
      rw [evalGate_eq (C.removeGate h₀ repl) ⟨k, hk⟩, C.evalGate_eq gOrig]
      have hne_used : ∀ (side : Bool),
          ∀ (p : Fin kOrig),
            (if side then C.leftIn gOrig else C.rightIn gOrig) = .inr p → p.val = h₀.val →
            C.evalWire (liftSum (le_of_lt h₀.isLt) repl) = C.evalGate h₀.val h₀.isLt := by
        intro side p hw hp
        rcases hgood with hval | ⟨hdeg0, _⟩
        · exact hval
        · exfalso
          have hu0 : C.usesGate gOrig h₀ = 0 := by
            have hle : C.usesGate gOrig h₀ ≤ C.outDeg h₀ :=
              Finset.single_le_sum (f := fun h ↦ C.usesGate h h₀) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ gOrig)
            omega
          dsimp only [usesGate] at hu0
          cases side
          · simp only [Bool.false_eq_true, ↓reduceIte] at hw
            have : liftSum (le_of_lt gOrig.isLt) (C.rightIn gOrig) = .inr h₀ := by
              rw [hw]; exact congrArg Sum.inr (Fin.ext hp)
            simp [this] at hu0
          · simp only [↓reduceIte] at hw
            have : liftSum (le_of_lt gOrig.isLt) (C.leftIn gOrig) = .inr h₀ := by
              rw [hw]; exact congrArg Sum.inr (Fin.ext hp)
            simp [this] at hu0
      exact congrArg₂ (· ∪ ·) (hmap (C.leftIn gOrig) (hne_used true))
        (hmap (C.rightIn gOrig) (hne_used false))
  intro i
  dsimp only [removeGate]
  cases ho : C.outs i with
  | inl j => rfl
  | inr g =>
    dsimp only
    by_cases hlt : g.val < h₀.val
    · simp only [hlt, ↓reduceDIte]
      change (C.removeGate h₀ repl).evalGate g.val _ = C.evalGate g.val _
      rw [hgate g.val (by omega)]
      simp only [hlt, ↓reduceIte]
    · by_cases heq : g.val = h₀.val
      · simp only [hlt, ↓reduceDIte]
        simp only [heq, ↓reduceDIte]
        rcases hgood with hval | ⟨_, hnoOut⟩
        · have hgEq : C.evalWire (.inr g) = C.evalGate h₀.val h₀.isLt := by
            change C.evalGate g.val g.isLt = C.evalGate h₀.val h₀.isLt
            congr 1
          rw [hgEq, ← hval]
          cases hrep : repl with
          | inl j => rfl
          | inr r =>
            change (C.removeGate h₀ (.inr r)).evalGate r.val _ = C.evalGate r.val _
            rw [← hrep, hgate r.val (by omega)]
            simp only [r.isLt, ↓reduceIte]
        · exact absurd (ho.trans (congrArg Sum.inr (Fin.ext heq))) (hnoOut i)
      · simp only [hlt, ↓reduceDIte]
        simp only [heq, ↓reduceDIte]
        have hnotlt : ¬ g.val - 1 < h₀.val := by omega
        change (C.removeGate h₀ repl).evalGate (g.val - 1) _ = C.evalGate g.val _
        rw [hgate (g.val - 1) (by omega)]
        simp only [hnotlt, ↓reduceIte]
        congr 1; omega

/-! ### Reachability and 4-Bucket Permutation Infrastructure -/

/-- `Reach C u v` holds when gate `u` can reach gate `v` in `C` (reflexive-transitive closure). -/
inductive Reach {n m : ℕ} (C : SymCircuit n m) : Fin C.size → Fin C.size → Prop where
  | refl (v : Fin C.size) : Reach C v v
  | step_left {u v w : Fin C.size} :
      liftSum (le_of_lt v.isLt) (C.leftIn v) = .inr u → Reach C v w → Reach C u w
  | step_right {u v w : Fin C.size} :
      liftSum (le_of_lt v.isLt) (C.rightIn v) = .inr u → Reach C v w → Reach C u w

theorem reach_subset {n m : ℕ} {C : SymCircuit n m} {u v : Fin C.size} (h : Reach C u v) :
    C.evalGate u.val u.isLt ⊆ C.evalGate v.val v.isLt := by
  induction h with
  | refl _ => exact Finset.Subset.refl _
  | @step_left u v _ hl _ ih =>
    refine Finset.Subset.trans ?_ ih
    rw [C.evalGate_eq v, hl]
    exact Finset.subset_union_left
  | @step_right u v _ hr _ ih =>
    refine Finset.Subset.trans ?_ ih
    rw [C.evalGate_eq v, hr]
    exact Finset.subset_union_right

/-- Reachability from gate `u` to a wire `w : Fin n ⊕ Fin C.size`. -/
@[expose] def reachWire {n m : ℕ} (C : SymCircuit n m) (u : Fin C.size) :
    Fin n ⊕ Fin C.size → Prop
  | .inl _ => False
  | .inr v => Reach C u v

theorem reachWire_subset {n m : ℕ} {C : SymCircuit n m} {u : Fin C.size}
    {w : Fin n ⊕ Fin C.size} (h : C.reachWire u w) :
    C.evalGate u.val u.isLt ⊆ C.evalWire w := by
  cases w with
  | inl _ => cases h
  | inr v => exact reach_subset h

/-- Map a raw input wire `w : Fin n ⊕ Fin s` through a topological permutation `π`. -/
@[expose] def permInWire {n s : ℕ} (π : Equiv.Perm (Fin s)) (g : Fin s)
    (w : Fin n ⊕ Fin s) (hw : ∀ u, w = .inr u → (π u).val < g.val) : Fin n ⊕ Fin g.val :=
  match w with
  | .inl j => .inl j
  | .inr u => .inr ⟨(π u).val, hw u rfl⟩

private theorem liftSum_permInWire {n s : ℕ} (π : Equiv.Perm (Fin s)) (g : Fin s)
    (w : Fin n ⊕ Fin s) (hw : ∀ u, w = .inr u → (π u).val < g.val) :
    liftSum (le_of_lt g.isLt) (permInWire π g w hw) = Sum.map id π w := by
  cases w <;> rfl

/-- Construct a `SymCircuit` from arbitrary raw gate inputs given a topological permutation `π` of
gates where every raw input gate precedes its consumer under `π`. -/
@[expose] def ofPerm {n m s : ℕ} (π : Equiv.Perm (Fin s))
    (rawL rawR : Fin s → Fin n ⊕ Fin s) (rawOut : Fin m → Fin n ⊕ Fin s)
    (hL : ∀ v u, rawL v = .inr u → (π u).val < (π v).val)
    (hR : ∀ v u, rawR v = .inr u → (π u).val < (π v).val) : SymCircuit n m where
  size := s
  leftIn g := permInWire π g (rawL (π.symm g)) fun u hu ↦ by
    have := hL (π.symm g) u hu; rwa [Equiv.apply_symm_apply] at this
  rightIn g := permInWire π g (rawR (π.symm g)) fun u hu ↦ by
    have := hR (π.symm g) u hu; rwa [Equiv.apply_symm_apply] at this
  outs i := Sum.map id π (rawOut i)

theorem ofPerm_size {n m s : ℕ} (π : Equiv.Perm (Fin s))
    (rawL rawR : Fin s → Fin n ⊕ Fin s) (rawOut : Fin m → Fin n ⊕ Fin s)
    (hL : ∀ v u, rawL v = .inr u → (π u).val < (π v).val)
    (hR : ∀ v u, rawR v = .inr u → (π u).val < (π v).val) :
    (ofPerm π rawL rawR rawOut hL hR).size = s :=
  rfl

theorem ofPerm_evalGate_eq {n m s : ℕ} (π : Equiv.Perm (Fin s))
    (rawL rawR : Fin s → Fin n ⊕ Fin s) (rawOut : Fin m → Fin n ⊕ Fin s)
    (hL : ∀ v u, rawL v = .inr u → (π u).val < (π v).val)
    (hR : ∀ v u, rawR v = .inr u → (π u).val < (π v).val)
    (v : Fin s) :
    let C' := ofPerm π rawL rawR rawOut hL hR
    let evalRaw : Fin n ⊕ Fin s → Finset (Fin n)
      | .inl j => {j}
      | .inr u => C'.evalGate (π u).val (π u).isLt
    C'.evalGate (π v).val (π v).isLt = evalRaw (rawL v) ∪ evalRaw (rawR v) := by
  dsimp only
  rw [evalGate_eq (ofPerm π rawL rawR rawOut hL hR) (π v)]
  have hL1 : liftSum (le_of_lt (π v).isLt) ((ofPerm π rawL rawR rawOut hL hR).leftIn (π v)) =
      Sum.map id π (rawL v) := by
    dsimp only [ofPerm]
    rw [liftSum_permInWire, Equiv.symm_apply_apply]
  have hR1 : liftSum (le_of_lt (π v).isLt) ((ofPerm π rawL rawR rawOut hL hR).rightIn (π v)) =
      Sum.map id π (rawR v) := by
    dsimp only [ofPerm]
    rw [liftSum_permInWire, Equiv.symm_apply_apply]
  congr 1
  · exact (congrArg (ofPerm π rawL rawR rawOut hL hR).evalWire hL1).trans
      (by cases rawL v <;> rfl)
  · exact (congrArg (ofPerm π rawL rawR rawOut hL hR).evalWire hR1).trans
      (by cases rawR v <;> rfl)

theorem ofPerm_evalOut_eq {n m s : ℕ} (π : Equiv.Perm (Fin s))
    (rawL rawR : Fin s → Fin n ⊕ Fin s) (rawOut : Fin m → Fin n ⊕ Fin s)
    (hL : ∀ v u, rawL v = .inr u → (π u).val < (π v).val)
    (hR : ∀ v u, rawR v = .inr u → (π u).val < (π v).val)
    (i : Fin m) :
    let C' := ofPerm π rawL rawR rawOut hL hR
    C'.evalWire (C'.outs i) =
      match rawOut i with
      | .inl j => {j}
      | .inr u => C'.evalGate (π u).val (π u).isLt := by
  dsimp only [ofPerm]
  cases rawOut i <;> rfl

/-- Given a bucket key `key : Fin s → ℕ`, construct the stable bucket-sorting permutation
`π : Equiv.Perm (Fin s)` where
`key u < key v ∨ (key u = key v ∧ u.val < v.val) → (π u).val < (π v).val`. -/
theorem exists_bucketPerm {s : ℕ} (key : Fin s → ℕ) :
    ∃ π : Equiv.Perm (Fin s),
      ∀ u v : Fin s, (key u < key v ∨ (key u = key v ∧ u.val < v.val)) →
        (π u).val < (π v).val := by
  let rank (u : Fin s) : Fin s :=
    ⟨(Finset.univ.filter fun w : Fin s ↦
        key w < key u ∨ (key w = key u ∧ w.val < u.val)).card, by
      have hnot : u ∉ Finset.univ.filter fun w : Fin s ↦
          key w < key u ∨ (key w = key u ∧ w.val < u.val) := by simp
      have hss : (Finset.univ.filter fun w : Fin s ↦
          key w < key u ∨ (key w = key u ∧ w.val < u.val)) ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
          fun h ↦ hnot (h.symm ▸ Finset.mem_univ u)⟩
      have hlt := Finset.card_lt_card hss
      rwa [Finset.card_univ, Fintype.card_fin] at hlt⟩
  have hmono : ∀ u v : Fin s, (key u < key v ∨ (key u = key v ∧ u.val < v.val)) →
      (rank u).val < (rank v).val := by
    intro u v huv
    dsimp only [rank]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩)
    · rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hw.2 with h1 | ⟨h1, h2⟩ <;> rcases huv with h3 | ⟨h3, h4⟩ <;> omega
    · have hu_in : u ∈ Finset.univ.filter fun w : Fin s ↦
          key w < key v ∨ (key w = key v ∧ w.val < v.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
      rw [← heq] at hu_in
      simp at hu_in
  have hinj : Function.Injective rank := by
    intro u v huv
    by_contra hne
    have hord : (key u < key v ∨ (key u = key v ∧ u.val < v.val)) ∨
        (key v < key u ∨ (key v = key u ∧ v.val < u.val)) := by
      have : u.val ≠ v.val := fun h ↦ hne (Fin.ext h)
      omega
    rcases hord with h | h
    · exact absurd (congrArg Fin.val huv) (ne_of_lt (hmono u v h))
    · exact absurd (congrArg Fin.val huv).symm (ne_of_lt (hmono v u h))
  exact ⟨Equiv.ofBijective rank (Finite.injective_iff_bijective.mp hinj), hmono⟩

end SymCircuit

end Papers.toc_v021a009
