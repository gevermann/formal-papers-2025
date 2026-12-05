module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, "Classical Fibonacci
   compositions", arXiv:2509.04493 (v1), https://arxiv.org/abs/2509.04493v1, DOI:
   https://doi.org/10.1080/00150517.2025.2556149. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Composition
import Mathlib.Tactic.NormNum

/-!
# Restricted Compositions and Block-Level Operations

Canonical definitions, restricted-composition classes, total counts, and block-level operations for
*Classical Fibonacci compositions* (Brian Hopkins, `arXiv:2509.04493v1`), built on `Composition n`
from `Mathlib.Combinatorics.Enumerative.Composition` and
`PaperLib.Combinatorics.Enumerative.Composition`.

## Main declarations

* `IsOneTwoComposition`, `OneTwoComp`, `oneTwoComps`, `c12`: compositions of `n` with parts in
  `{1, 2}` (`C_{12}(n)` and `c_{12}(n)`).
* `IsOddComposition`, `OddComp`, `oddComps`, `codd`: compositions of `n` with all parts odd
  (`C_o(n)` and `c_o(n)`).
* `IsAtLeastTwoComposition`, `AtLeastTwoComp`, `atLeastTwoComps`, `chat1`: compositions of `n`
  with all parts at least `2` (`C_{\hat{1}}(n)` and `c_{\hat{1}}(n)`).
* `compCount`, `compCount_zero`, `compCount_succ`, `compCount_eq_two_pow`,
  `compCount_five_eq_sixteen`, `composition_five_blocks`: total composition count
  `c(n) = 2^{n - 1}` (`c(0) = 1`) and concrete `C(5)` enumeration.
* `compOfBlocks`, `castEquiv`, `snocComp`, `consComp`, `dropLastOfLastEq`, `bumpLast`,
  `unbumpLast`, `dropEndpointsComp`, `addEndpointsComp`: block-level composition operations and
  restriction-preservation lemmas.

## Source correspondence

* Section 1 (`CFCx2.tex:79-88`): `compCount`, `compCount_zero`, `compCount_succ`,
  `compCount_eq_two_pow`, `compCount_five_eq_sixteen`, `composition_five_blocks`.
* Section 2 (`CFCx2.tex:137`): `IsOneTwoComposition`, `OneTwoComp`, `oneTwoComps`, `c12`.
* Section 3 (`CFCx2.tex:187,247`): `IsOddComposition`, `OddComp`, `oddComps`, `codd`,
  `IsAtLeastTwoComposition`, `AtLeastTwoComp`, `atLeastTwoComps`, `chat1`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_04493

public section

/-! ### Restricted composition predicates, subtypes, and counts -/

/-- A composition `c : Composition n` belongs to `C_{12}(n)` if every part lies in `{1, 2}`. -/
def IsOneTwoComposition {n : ℕ} (c : Composition n) : Prop :=
  ∀ b ∈ c.blocks, b = 1 ∨ b = 2

/-- Definitional unfolding of `IsOneTwoComposition`. -/
theorem isOneTwoComposition_def {n : ℕ} (c : Composition n) :
    IsOneTwoComposition c = ∀ b ∈ c.blocks, b = 1 ∨ b = 2 := by
  rfl

/-- Characterization of `IsOneTwoComposition`. -/
@[simp, grind =]
theorem isOneTwoComposition_iff {n : ℕ} {c : Composition n} :
    IsOneTwoComposition c ↔ ∀ b ∈ c.blocks, b = 1 ∨ b = 2 :=
  Iff.rfl

/-- Decidability of `IsOneTwoComposition`. -/
instance instDecidableIsOneTwoComposition {n : ℕ} (c : Composition n) :
    Decidable (IsOneTwoComposition c) :=
  inferInstanceAs (Decidable (∀ b ∈ c.blocks, b = 1 ∨ b = 2))

/-- A composition `c : Composition n` belongs to `C_o(n)` if every part is odd. -/
def IsOddComposition {n : ℕ} (c : Composition n) : Prop :=
  ∀ b ∈ c.blocks, Odd b

/-- Definitional unfolding of `IsOddComposition`. -/
theorem isOddComposition_def {n : ℕ} (c : Composition n) :
    IsOddComposition c = ∀ b ∈ c.blocks, Odd b := by
  rfl

/-- Characterization of `IsOddComposition`. -/
@[simp, grind =]
theorem isOddComposition_iff {n : ℕ} {c : Composition n} :
    IsOddComposition c ↔ ∀ b ∈ c.blocks, Odd b :=
  Iff.rfl

/-- Decidability of `IsOddComposition`. -/
instance instDecidableIsOddComposition {n : ℕ} (c : Composition n) :
    Decidable (IsOddComposition c) :=
  inferInstanceAs (Decidable (∀ b ∈ c.blocks, Odd b))

/-- A composition `c : Composition n` belongs to `C_{\hat{1}}(n)` if every part is at least `2`.
-/
def IsAtLeastTwoComposition {n : ℕ} (c : Composition n) : Prop :=
  ∀ b ∈ c.blocks, 2 ≤ b

/-- Definitional unfolding of `IsAtLeastTwoComposition`. -/
theorem isAtLeastTwoComposition_def {n : ℕ} (c : Composition n) :
    IsAtLeastTwoComposition c = ∀ b ∈ c.blocks, 2 ≤ b := by
  rfl

/-- Characterization of `IsAtLeastTwoComposition`. -/
@[simp, grind =]
theorem isAtLeastTwoComposition_iff {n : ℕ} {c : Composition n} :
    IsAtLeastTwoComposition c ↔ ∀ b ∈ c.blocks, 2 ≤ b :=
  Iff.rfl

/-- Decidability of `IsAtLeastTwoComposition`. -/
instance instDecidableIsAtLeastTwoComposition {n : ℕ} (c : Composition n) :
    Decidable (IsAtLeastTwoComposition c) :=
  inferInstanceAs (Decidable (∀ b ∈ c.blocks, 2 ≤ b))

/-- Subtype of compositions of `n` with parts restricted to `{1, 2}`, i.e. `C_{12}(n)`. -/
abbrev OneTwoComp (n : ℕ) := { c : Composition n // IsOneTwoComposition c }

/-- Subtype of compositions of `n` with all parts odd, i.e. `C_o(n)`. -/
abbrev OddComp (n : ℕ) := { c : Composition n // IsOddComposition c }

/-- Subtype of compositions of `n` with all parts at least `2`, i.e. `C_{\hat{1}}(n)`. -/
abbrev AtLeastTwoComp (n : ℕ) := { c : Composition n // IsAtLeastTwoComposition c }

/-- The finite set `C_{12}(n)` of compositions of `n` with parts in `{1, 2}`. -/
def oneTwoComps (n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter IsOneTwoComposition

/-- Definitional unfolding of `oneTwoComps`. -/
theorem oneTwoComps_def (n : ℕ) :
    oneTwoComps n = Finset.univ.filter IsOneTwoComposition := by
  rfl

/-- Membership characterization for `oneTwoComps`. -/
@[simp, grind =]
theorem mem_oneTwoComps_iff {n : ℕ} {c : Composition n} :
    c ∈ oneTwoComps n ↔ IsOneTwoComposition c := by
  simp [oneTwoComps_def]

/-- The finite set `C_o(n)` of compositions of `n` with all parts odd. -/
def oddComps (n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter IsOddComposition

/-- Definitional unfolding of `oddComps`. -/
theorem oddComps_def (n : ℕ) :
    oddComps n = Finset.univ.filter IsOddComposition := by
  rfl

/-- Membership characterization for `oddComps`. -/
@[simp, grind =]
theorem mem_oddComps_iff {n : ℕ} {c : Composition n} :
    c ∈ oddComps n ↔ IsOddComposition c := by
  simp [oddComps_def]

/-- The finite set `C_{\hat{1}}(n)` of compositions of `n` with all parts at least `2`. -/
def atLeastTwoComps (n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter IsAtLeastTwoComposition

/-- Definitional unfolding of `atLeastTwoComps`. -/
theorem atLeastTwoComps_def (n : ℕ) :
    atLeastTwoComps n = Finset.univ.filter IsAtLeastTwoComposition := by
  rfl

/-- Membership characterization for `atLeastTwoComps`. -/
@[simp, grind =]
theorem mem_atLeastTwoComps_iff {n : ℕ} {c : Composition n} :
    c ∈ atLeastTwoComps n ↔ IsAtLeastTwoComposition c := by
  simp [atLeastTwoComps_def]

/-- The count `c_{12}(n) = |C_{12}(n)|`. -/
def c12 (n : ℕ) : ℕ :=
  (oneTwoComps n).card

/-- Definitional unfolding of `c12`. -/
theorem c12_def (n : ℕ) : c12 n = (oneTwoComps n).card := by
  rfl

/-- `c12 n` equals `Fintype.card (OneTwoComp n)`. -/
theorem c12_eq_card_subtype (n : ℕ) : c12 n = Fintype.card (OneTwoComp n) := by
  rw [c12_def, oneTwoComps_def, Fintype.card_subtype]

/-- The count `c_o(n) = |C_o(n)|`. -/
def codd (n : ℕ) : ℕ :=
  (oddComps n).card

/-- Definitional unfolding of `codd`. -/
theorem codd_def (n : ℕ) : codd n = (oddComps n).card := by
  rfl

/-- `codd n` equals `Fintype.card (OddComp n)`. -/
theorem codd_eq_card_subtype (n : ℕ) : codd n = Fintype.card (OddComp n) := by
  rw [codd_def, oddComps_def, Fintype.card_subtype]

/-- The count `c_{\hat{1}}(n) = |C_{\hat{1}}(n)|`. -/
def chat1 (n : ℕ) : ℕ :=
  (atLeastTwoComps n).card

/-- Definitional unfolding of `chat1`. -/
theorem chat1_def (n : ℕ) : chat1 n = (atLeastTwoComps n).card := by
  rfl

/-- `chat1 n` equals `Fintype.card (AtLeastTwoComp n)`. -/
theorem chat1_eq_card_subtype (n : ℕ) : chat1 n = Fintype.card (AtLeastTwoComp n) := by
  rw [chat1_def, atLeastTwoComps_def, Fintype.card_subtype]

/-! ### Total count and concrete `C(5)` enumeration -/

/-- The total count `c(n) = |C(n)|` of unrestricted integer compositions of `n`. -/
def compCount (n : ℕ) : ℕ :=
  Fintype.card (Composition n)

/-- Definitional unfolding of `compCount`. -/
theorem compCount_def (n : ℕ) : compCount n = Fintype.card (Composition n) := by
  rfl

/-- MacMahon's formula `c(n) = 2^{n - 1}` (including the convention `c(0) = 1`). -/
theorem compCount_eq_two_pow (n : ℕ) : compCount n = 2 ^ (n - 1) := by
  rw [compCount_def, composition_card]

/-- Convention `c(0) = 1`. -/
theorem compCount_zero : compCount 0 = 1 := by
  rw [compCount_eq_two_pow]
  norm_num

/-- For positive `n + 1`, `c(n + 1) = 2^n`. -/
theorem compCount_succ (n : ℕ) : compCount (n + 1) = 2 ^ n := by
  simpa using compCount_eq_two_pow (n + 1)

/-- Concrete check from Section 1: `c(5) = 16`. -/
theorem compCount_five_eq_sixteen : compCount 5 = 16 := by
  rw [compCount_eq_two_pow]
  norm_num

/-! ### Block-level composition constructors and endpoint operations -/

/-- Construct a `Composition n` from a list of positive integers summing to `n`. -/
def compOfBlocks {n : ℕ} (l : List ℕ) (hpos : ∀ b ∈ l, 0 < b) (hsum : l.sum = n) :
    Composition n :=
  ⟨l, fun hb ↦ hpos _ hb, hsum⟩

/-- Definitional unfolding of `compOfBlocks`. -/
theorem compOfBlocks_def {n : ℕ} (l : List ℕ) (hpos : ∀ b ∈ l, 0 < b) (hsum : l.sum = n) :
    compOfBlocks l hpos hsum = ⟨l, fun hb ↦ hpos _ hb, hsum⟩ := by
  rfl

/-- Block list of `compOfBlocks`. -/
@[simp, grind =]
theorem blocks_compOfBlocks {n : ℕ} (l : List ℕ) (hpos : ∀ b ∈ l, 0 < b) (hsum : l.sum = n) :
    (compOfBlocks l hpos hsum).blocks = l := by
  rfl

/-- Concrete Section 1 check (`CFCx2.tex:82-86`): the 16 compositions of `5`. -/
theorem composition_five_blocks :
    Finset.univ.image (Composition.blocks (n := 5)) =
      ({ [5], [4, 1], [3, 2], [3, 1, 1], [2, 3], [2, 2, 1], [2, 1, 2], [2, 1, 1, 1],
         [1, 4], [1, 3, 1], [1, 2, 2], [1, 2, 1, 1], [1, 1, 3], [1, 1, 2, 1], [1, 1, 1, 2],
         [1, 1, 1, 1, 1] } : Finset (List ℕ)) := by
  let s : Finset (List ℕ) :=
    { [5], [4, 1], [3, 2], [3, 1, 1], [2, 3], [2, 2, 1], [2, 1, 2], [2, 1, 1, 1],
      [1, 4], [1, 3, 1], [1, 2, 2], [1, 2, 1, 1], [1, 1, 3], [1, 1, 2, 1], [1, 1, 1, 2],
      [1, 1, 1, 1, 1] }
  have hsub : s ⊆ Finset.univ.image (Composition.blocks (n := 5)) := by
    intro l hl
    have hok : (∀ b ∈ l, 0 < b) ∧ l.sum = 5 := by
      revert l hl
      decide
    exact Finset.mem_image.mpr
      ⟨compOfBlocks l hok.1 hok.2, Finset.mem_univ _, blocks_compOfBlocks l hok.1 hok.2⟩
  have hinj : Function.Injective (Composition.blocks (n := 5)) :=
    fun c₁ c₂ h ↦ Composition.ext h
  have hcard : (Finset.univ.image (Composition.blocks (n := 5))).card ≤ s.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← compCount_def,
      compCount_five_eq_sixteen]
    decide
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

/-- Any composition of a positive integer `n ≥ 1` has a nonempty block list. -/
theorem blocks_ne_nil_of_pos {n : ℕ} (hn : 1 ≤ n) (c : Composition n) : c.blocks ≠ [] := by
  intro h
  have hn0 := c.blocks_eq_nil.mp h
  omega

/-- Cast equivalence `Composition m ≃ Composition n` along `m = n`. -/
def castEquiv {m n : ℕ} (hmn : m = n) : Composition m ≃ Composition n where
  toFun c := c.cast hmn
  invFun c := c.cast hmn.symm
  left_inv _ := Composition.ext rfl
  right_inv _ := Composition.ext rfl

/-- Forward application of `castEquiv`. -/
@[simp]
theorem castEquiv_apply {m n : ℕ} (hmn : m = n) (c : Composition m) :
    castEquiv hmn c = c.cast hmn := by
  rfl

/-- Inverse application of `castEquiv`. -/
@[simp]
theorem castEquiv_symm_apply {m n : ℕ} (hmn : m = n) (c : Composition n) :
    (castEquiv hmn).symm c = c.cast hmn.symm := by
  rfl

/-- Append a single positive part `k` to the end of `c : Composition n`. -/
def snocComp {n : ℕ} (c : Composition n) (k : ℕ) (hk : 0 < k) : Composition (n + k) :=
  c.append (Composition.single k hk)

/-- Definitional unfolding of `snocComp`. -/
theorem snocComp_def {n : ℕ} (c : Composition n) (k : ℕ) (hk : 0 < k) :
    snocComp c k hk = c.append (Composition.single k hk) := by
  rfl

/-- Block list of `snocComp`. -/
@[simp, grind =]
theorem blocks_snocComp {n : ℕ} (c : Composition n) (k : ℕ) (hk : 0 < k) :
    (snocComp c k hk).blocks = c.blocks ++ [k] := by
  rfl

/-- Prepend a single positive part `k` to the front of `c : Composition n`. -/
def consComp {k n : ℕ} (hk : 0 < k) (c : Composition n) : Composition (k + n) :=
  (Composition.single k hk).append c

/-- Definitional unfolding of `consComp`. -/
theorem consComp_def {k n : ℕ} (hk : 0 < k) (c : Composition n) :
    consComp hk c = (Composition.single k hk).append c := by
  rfl

/-- Block list of `consComp`. -/
@[simp, grind =]
theorem blocks_consComp {k n : ℕ} (hk : 0 < k) (c : Composition n) :
    (consComp hk c).blocks = k :: c.blocks := by
  rfl

/-- Remove the final part `k` of a composition `c` given `c.blocks.getLast? = some k`. -/
def dropLastOfLastEq {n k : ℕ} (c : Composition n) (hlast : c.blocks.getLast? = some k) :
    Composition (n - k) :=
  let hne : c.blocks ≠ [] := by
    intro hnil
    simp [hnil] at hlast
  compOfBlocks c.blocks.dropLast
    (fun b hb ↦ c.blocks_pos (List.mem_of_mem_dropLast hb))
    (by
      have hconcat : c.blocks.dropLast ++ [c.blocks.getLast hne] = c.blocks :=
        List.dropLast_concat_getLast hne
      have hget : c.blocks.getLast hne = k := by
        rw [List.getLast?_eq_some_getLast hne] at hlast
        exact Option.some.inj hlast
      have hsum := congrArg List.sum hconcat
      rw [List.sum_append, List.sum_singleton, hget, c.blocks_sum] at hsum
      omega)

/-- Block list of `dropLastOfLastEq`. -/
@[simp, grind =]
theorem blocks_dropLastOfLastEq {n k : ℕ} (c : Composition n)
    (hlast : c.blocks.getLast? = some k) :
    (dropLastOfLastEq c hlast).blocks = c.blocks.dropLast := by
  rfl

/-- Increase the final part of a nonempty composition `c : Composition n` (`1 ≤ n`) by `d`. -/
def bumpLast {n : ℕ} (hn : 1 ≤ n) (c : Composition n) (d : ℕ) : Composition (n + d) :=
  let hne := blocks_ne_nil_of_pos hn c
  compOfBlocks (c.blocks.dropLast ++ [c.blocks.getLast hne + d])
    (fun b hb ↦ by
      rcases List.mem_append.mp hb with h1 | h2
      · exact c.blocks_pos (List.mem_of_mem_dropLast h1)
      · rw [List.mem_singleton] at h2
        have hpos := c.blocks_pos (List.getLast_mem hne)
        omega)
    (by
      have hsum := congrArg List.sum (List.dropLast_concat_getLast hne)
      rw [List.sum_append, List.sum_singleton, c.blocks_sum] at hsum
      rw [List.sum_append, List.sum_singleton]
      omega)

/-- Block list of `bumpLast`. -/
@[simp, grind =]
theorem blocks_bumpLast {n : ℕ} (hn : 1 ≤ n) (c : Composition n) (d : ℕ) :
    (bumpLast hn c d).blocks =
      c.blocks.dropLast ++ [c.blocks.getLast (blocks_ne_nil_of_pos hn c) + d] := by
  rfl

/-- Decrease the final part of `c : Composition n` (`1 ≤ n`) by `d` when it exceeds `d`. -/
def unbumpLast {n : ℕ} (hn : 1 ≤ n) (c : Composition n) (d : ℕ)
    (hd : d < c.blocks.getLast (blocks_ne_nil_of_pos hn c)) : Composition (n - d) :=
  let hne := blocks_ne_nil_of_pos hn c
  compOfBlocks (c.blocks.dropLast ++ [c.blocks.getLast hne - d])
    (fun b hb ↦ by
      rcases List.mem_append.mp hb with h1 | h2
      · exact c.blocks_pos (List.mem_of_mem_dropLast h1)
      · rw [List.mem_singleton] at h2
        omega)
    (by
      have hsum := congrArg List.sum (List.dropLast_concat_getLast hne)
      rw [List.sum_append, List.sum_singleton, c.blocks_sum] at hsum
      rw [List.sum_append, List.sum_singleton]
      omega)

/-- Block list of `unbumpLast`. -/
@[simp, grind =]
theorem blocks_unbumpLast {n : ℕ} (hn : 1 ≤ n) (c : Composition n) (d : ℕ)
    (hd : d < c.blocks.getLast (blocks_ne_nil_of_pos hn c)) :
    (unbumpLast hn c d hd).blocks =
      c.blocks.dropLast ++ [c.blocks.getLast (blocks_ne_nil_of_pos hn c) - d] := by
  rfl

/-- Drop the initial part `1` and final part `1` from a composition `c : Composition n`
satisfying `c.blocks.head? = some 1` and `c.blocks.getLast? = some 1` (`2 ≤ n`). -/
def dropEndpointsComp {n : ℕ} (hn : 2 ≤ n) (c : Composition n)
    (hhead : c.blocks.head? = some 1) (hlast : c.blocks.getLast? = some 1) :
    Composition (n - 2) :=
  compOfBlocks c.blocks.tail.dropLast
    (fun b hb ↦ c.blocks_pos (List.mem_of_mem_tail (List.mem_of_mem_dropLast hb)))
    (by
      have hne : c.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c
      obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil hne
      have ha1 : a = 1 := by
        rw [ht, List.head?_cons, Option.some.injEq] at hhead
        exact hhead
      subst ha1
      have htne : t ≠ [] := by
        intro hnil
        have hsum := c.blocks_sum
        rw [ht, hnil, List.sum_singleton] at hsum
        omega
      have htail : c.blocks.tail = t := by simp [ht]
      have hlast_t : t.getLast htne = 1 := by
        have hgt : c.blocks.getLast hne = t.getLast htne := by simp [ht, htne]
        rw [List.getLast?_eq_some_getLast hne, hgt, Option.some.injEq] at hlast
        exact hlast
      have hconcat := congrArg List.sum (List.dropLast_concat_getLast htne)
      rw [List.sum_append, List.sum_singleton, hlast_t] at hconcat
      have hsum := c.blocks_sum
      rw [ht, List.sum_cons] at hsum
      rw [htail]
      omega)

/-- Block list of `dropEndpointsComp`. -/
@[simp, grind =]
theorem blocks_dropEndpointsComp {n : ℕ} (hn : 2 ≤ n) (c : Composition n)
    (hhead : c.blocks.head? = some 1) (hlast : c.blocks.getLast? = some 1) :
    (dropEndpointsComp hn c hhead hlast).blocks = c.blocks.tail.dropLast := by
  rfl

/-- Prepend a part `1` and append a part `1` to a composition `c : Composition m`. -/
def addEndpointsComp {m : ℕ} (c : Composition m) : Composition (m + 2) :=
  compOfBlocks (1 :: (c.blocks ++ [1]))
    (fun b hb ↦ by
      rw [List.mem_cons, List.mem_append, List.mem_singleton] at hb
      rcases hb with rfl | hb | rfl
      · exact Nat.one_pos
      · exact c.blocks_pos hb
      · exact Nat.one_pos)
    (by
      rw [List.sum_cons, List.sum_append, List.sum_singleton, c.blocks_sum]
      omega)

/-- Block list of `addEndpointsComp`. -/
@[simp, grind =]
theorem blocks_addEndpointsComp {m : ℕ} (c : Composition m) :
    (addEndpointsComp c).blocks = 1 :: (c.blocks ++ [1]) := by
  rfl

/-- Initial part of `addEndpointsComp c` is `1`. -/
theorem head?_addEndpointsComp {m : ℕ} (c : Composition m) :
    (addEndpointsComp c).blocks.head? = some 1 := by
  simp

/-- Final part of `addEndpointsComp c` is `1`. -/
theorem getLast?_addEndpointsComp {m : ℕ} (c : Composition m) :
    (addEndpointsComp c).blocks.getLast? = some 1 := by
  rw [blocks_addEndpointsComp, List.getLast?_cons, List.getLast?_append_of_ne_nil _ (by simp)]
  simp

/-- Dropping endpoints after adding endpoints recovers the original composition up to cast. -/
@[simp]
theorem dropEndpointsComp_addEndpointsComp {m : ℕ} (c : Composition m) :
    dropEndpointsComp (by omega : 2 ≤ m + 2) (addEndpointsComp c)
      (head?_addEndpointsComp c) (getLast?_addEndpointsComp c) = c.cast (by omega) := by
  ext1
  simp [List.tail_cons]

/-- Adding endpoints after dropping endpoints recovers the original composition. -/
@[simp]
theorem addEndpointsComp_dropEndpointsComp {n : ℕ} (hn : 2 ≤ n) (c : Composition n)
    (hhead : c.blocks.head? = some 1) (hlast : c.blocks.getLast? = some 1) :
    (addEndpointsComp (dropEndpointsComp hn c hhead hlast)).cast (by omega) = c := by
  ext1
  have hne : c.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c
  obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil hne
  have ha1 : a = 1 := by
    rw [ht, List.head?_cons, Option.some.injEq] at hhead
    exact hhead
  subst ha1
  have htne : t ≠ [] := by
    intro hnil
    have hsum := c.blocks_sum
    rw [ht, hnil, List.sum_singleton] at hsum
    omega
  have hlast_t : t.getLast htne = 1 := by
    have hgt : c.blocks.getLast hne = t.getLast htne := by simp [ht, htne]
    rw [List.getLast?_eq_some_getLast hne, hgt, Option.some.injEq] at hlast
    exact hlast
  simp only [Composition.cast_blocks, blocks_addEndpointsComp, blocks_dropEndpointsComp, ht,
    List.tail_cons]
  congr 1
  simpa [hlast_t] using List.dropLast_concat_getLast htne

/-! ### Preservation lemmas for restricted composition predicates -/

/-- Casting preserves `IsOneTwoComposition`. -/
theorem isOneTwoComposition_cast {m n : ℕ} (c : Composition m) (hmn : m = n) :
    IsOneTwoComposition (c.cast hmn) ↔ IsOneTwoComposition c := by
  simp [isOneTwoComposition_iff]

/-- Casting preserves `IsOddComposition`. -/
theorem isOddComposition_cast {m n : ℕ} (c : Composition m) (hmn : m = n) :
    IsOddComposition (c.cast hmn) ↔ IsOddComposition c := by
  simp [isOddComposition_iff]

/-- Casting preserves `IsAtLeastTwoComposition`. -/
theorem isAtLeastTwoComposition_cast {m n : ℕ} (c : Composition m) (hmn : m = n) :
    IsAtLeastTwoComposition (c.cast hmn) ↔ IsAtLeastTwoComposition c := by
  simp [isAtLeastTwoComposition_iff]

/-- Appending `1` or `2` preserves `IsOneTwoComposition`. -/
theorem isOneTwoComposition_snocComp {n : ℕ} {c : Composition n} {k : ℕ} (hk : 0 < k)
    (hc : IsOneTwoComposition c) (hk12 : k = 1 ∨ k = 2) :
    IsOneTwoComposition (snocComp c k hk) := by
  intro b hb
  rw [blocks_snocComp, List.mem_append, List.mem_singleton] at hb
  rcases hb with hbc | rfl
  · exact hc b hbc
  · exact hk12

/-- Adding endpoints `1` preserves `IsOneTwoComposition`. -/
theorem isOneTwoComposition_addEndpointsComp {m : ℕ} {c : Composition m}
    (hc : IsOneTwoComposition c) : IsOneTwoComposition (addEndpointsComp c) := by
  intro b hb
  rw [blocks_addEndpointsComp, List.mem_cons, List.mem_append, List.mem_singleton] at hb
  rcases hb with rfl | hbc | rfl
  · exact Or.inl rfl
  · exact hc b hbc
  · exact Or.inl rfl

/-- Dropping endpoints `1` preserves `IsOneTwoComposition`. -/
theorem isOneTwoComposition_dropEndpointsComp {n : ℕ} (hn : 2 ≤ n) {c : Composition n}
    (hc : IsOneTwoComposition c) (hhead : c.blocks.head? = some 1)
    (hlast : c.blocks.getLast? = some 1) :
    IsOneTwoComposition (dropEndpointsComp hn c hhead hlast) := by
  intro b hb
  rw [blocks_dropEndpointsComp] at hb
  exact hc b (List.mem_of_mem_tail (List.mem_of_mem_dropLast hb))

/-- Dropping the last block preserves `IsOneTwoComposition`. -/
theorem isOneTwoComposition_dropLastOfLastEq {n k : ℕ} {c : Composition n}
    (hc : IsOneTwoComposition c) (hlast : c.blocks.getLast? = some k) :
    IsOneTwoComposition (dropLastOfLastEq c hlast) := by
  intro b hb
  rw [blocks_dropLastOfLastEq] at hb
  exact hc b (List.mem_of_mem_dropLast hb)

/-- Appending an odd block preserves `IsOddComposition`. -/
theorem isOddComposition_snocComp {n : ℕ} {c : Composition n} {k : ℕ} (hk : 0 < k)
    (hc : IsOddComposition c) (hkodd : Odd k) :
    IsOddComposition (snocComp c k hk) := by
  intro b hb
  rw [blocks_snocComp, List.mem_append, List.mem_singleton] at hb
  rcases hb with hbc | rfl
  · exact hc b hbc
  · exact hkodd

/-- Dropping the last block preserves `IsOddComposition`. -/
theorem isOddComposition_dropLastOfLastEq {n k : ℕ} {c : Composition n}
    (hc : IsOddComposition c) (hlast : c.blocks.getLast? = some k) :
    IsOddComposition (dropLastOfLastEq c hlast) := by
  intro b hb
  rw [blocks_dropLastOfLastEq] at hb
  exact hc b (List.mem_of_mem_dropLast hb)

/-- Adding `2` to the last block preserves `IsOddComposition`. -/
theorem isOddComposition_bumpLast_two {n : ℕ} (hn : 1 ≤ n) {c : Composition n}
    (hc : IsOddComposition c) : IsOddComposition (bumpLast hn c 2) := by
  intro b hb
  rw [blocks_bumpLast, List.mem_append, List.mem_singleton] at hb
  rcases hb with h1 | rfl
  · exact hc b (List.mem_of_mem_dropLast h1)
  · have hodd := hc _ (List.getLast_mem (blocks_ne_nil_of_pos hn c))
    simpa [Nat.odd_add] using hodd

/-- Subtracting `2` from a final odd block `≥ 3` preserves `IsOddComposition`. -/
theorem isOddComposition_unbumpLast_two {n : ℕ} (hn : 1 ≤ n) {c : Composition n}
    (hc : IsOddComposition c) (hd : 2 < c.blocks.getLast (blocks_ne_nil_of_pos hn c)) :
    IsOddComposition (unbumpLast hn c 2 hd) := by
  intro b hb
  rw [blocks_unbumpLast, List.mem_append, List.mem_singleton] at hb
  rcases hb with h1 | rfl
  · exact hc b (List.mem_of_mem_dropLast h1)
  · obtain ⟨k, hk⟩ := hc _ (List.getLast_mem (blocks_ne_nil_of_pos hn c))
    refine ⟨k - 1, ?_⟩
    omega

/-- Appending a block `≥ 2` preserves `IsAtLeastTwoComposition`. -/
theorem isAtLeastTwoComposition_snocComp {n : ℕ} {c : Composition n} {k : ℕ} (hk : 0 < k)
    (hc : IsAtLeastTwoComposition c) (hk2 : 2 ≤ k) :
    IsAtLeastTwoComposition (snocComp c k hk) := by
  intro b hb
  rw [blocks_snocComp, List.mem_append, List.mem_singleton] at hb
  rcases hb with hbc | rfl
  · exact hc b hbc
  · exact hk2

/-- Dropping the last block preserves `IsAtLeastTwoComposition`. -/
theorem isAtLeastTwoComposition_dropLastOfLastEq {n k : ℕ} {c : Composition n}
    (hc : IsAtLeastTwoComposition c) (hlast : c.blocks.getLast? = some k) :
    IsAtLeastTwoComposition (dropLastOfLastEq c hlast) := by
  intro b hb
  rw [blocks_dropLastOfLastEq] at hb
  exact hc b (List.mem_of_mem_dropLast hb)

/-- Adding `d` to the last block preserves `IsAtLeastTwoComposition`. -/
theorem isAtLeastTwoComposition_bumpLast {n : ℕ} (hn : 1 ≤ n) {c : Composition n}
    (hc : IsAtLeastTwoComposition c) (d : ℕ) : IsAtLeastTwoComposition (bumpLast hn c d) := by
  intro b hb
  rw [blocks_bumpLast, List.mem_append, List.mem_singleton] at hb
  rcases hb with h1 | rfl
  · exact hc b (List.mem_of_mem_dropLast h1)
  · have h2 := hc _ (List.getLast_mem (blocks_ne_nil_of_pos hn c))
    omega

/-- Subtracting `1` from a final block `≥ 3` preserves `IsAtLeastTwoComposition`. -/
theorem isAtLeastTwoComposition_unbumpLast_one {n : ℕ} (hn : 1 ≤ n) {c : Composition n}
    (hc : IsAtLeastTwoComposition c) (hd : 2 < c.blocks.getLast (blocks_ne_nil_of_pos hn c)) :
    IsAtLeastTwoComposition (unbumpLast hn c 1 (by omega)) := by
  intro b hb
  rw [blocks_unbumpLast, List.mem_append, List.mem_singleton] at hb
  rcases hb with h1 | rfl
  · exact hc b (List.mem_of_mem_dropLast h1)
  · omega

end

end Papers.arxiv_2509_04493
