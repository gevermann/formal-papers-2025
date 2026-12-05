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

public import Papers.arxiv_2509_04493.Compositions
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Fibonacci Enumeration of Classical Restricted Compositions

Formalizes the bijective recurrence proofs and closed-form Fibonacci counts for the three
classical Fibonacci composition families in *Classical Fibonacci compositions* (Brian Hopkins,
`arXiv:2509.04493v1`), together with all concrete enumeration examples and bijection figures from
Sections 2 and 3.

## Main declarations

* `oneTwoRecurrenceEquiv`, `c12_recurrence`, `c12_zero`, `c12_one`, `c12_two`, `c12_eq_fib_succ`,
  `card_oneTwoComps_of_one_le`: bijective recurrence `C_{12}(n - 1) ⊕ C_{12}(n - 2) ≃ C_{12}(n)`
  (`n ≥ 3`) and `c_{12}(n) = F_{n + 1}`.
* `oddRecurrenceEquiv`, `codd_recurrence`, `codd_zero`, `codd_one`, `codd_two`, `card_oddComps`:
  bijective recurrence `C_o(n - 1) ⊕ C_o(n - 2) ≃ C_o(n)` (`n ≥ 3`) and `c_o(n) = F_n` (`n ≥ 1`).
* `atLeastTwoRecurrenceEquiv`, `chat1_recurrence`, `chat1_zero`, `chat1_one`, `chat1_two`,
  `chat1_three`, `card_atLeastTwoComps`, `card_atLeastTwoComps_of_pos`: bijective recurrence
  `C_{\hat{1}}(n - 1) ⊕ C_{\hat{1}}(n - 2) ≃ C_{\hat{1}}(n)` (`n ≥ 4`) and
  `c_{\hat{1}}(n) = F_{n - 1}` (`n ≥ 1`, `n ≥ 2`).
* `oneTwoComps_five_blocks`, `c12_five_eq_eight`, `oneTwoRecurrenceEquiv_five_examples`,
  `oddComps_five_blocks`, `codd_five_eq_five`, `oddRecurrenceEquiv_six_examples`,
  `atLeastTwoComps_five_blocks`, `chat1_five_eq_three`,
  `atLeastTwoRecurrenceEquiv_seven_examples`: concrete `n = 5` sets and explicit bijection
  evaluations on all figure examples.

## Source correspondence

* Section 2 (`CFCx2.tex:117-139`), Figure `\ref{qm}`: `oneTwoComps_five_blocks`,
  `c12_five_eq_eight`.
* Section 2 (`CFCx2.tex:141-173`), Proposition `\ref{C12}`: `oneTwoRecurrenceEquiv`,
  `blocks_oneTwoRecurrenceEquiv_inl`, `blocks_oneTwoRecurrenceEquiv_inr`, `c12_recurrence`,
  `c12_zero`, `c12_one`, `c12_two`, `c12_eq_fib_succ`, `card_oneTwoComps_of_one_le`.
* Section 2 (`CFCx2.tex:145-159, 176`), Figure `\ref{C12ex}`:
  `oneTwoRecurrenceEquiv_five_examples`.
* Section 3 (`CFCx2.tex:187-189`): `oddComps_five_blocks`, `codd_five_eq_five`.
* Section 3 (`CFCx2.tex:191-241`), Proposition `\ref{Codd}`: `oddRecurrenceEquiv`,
  `blocks_oddRecurrenceEquiv_inl`, `blocks_oddRecurrenceEquiv_inr`, `codd_recurrence`,
  `codd_zero`, `codd_one`, `codd_two`, `card_oddComps`.
* Section 3 (`CFCx2.tex:199-213, 243`), Figure `\ref{Coddex}`: `oddRecurrenceEquiv_six_examples`.
* Section 3 (`CFCx2.tex:247-249`): `atLeastTwoComps_five_blocks`, `chat1_five_eq_three`.
* Section 3 (`CFCx2.tex:251-267`), Proposition `\ref{Chat1}`: `atLeastTwoRecurrenceEquiv`,
  `blocks_atLeastTwoRecurrenceEquiv_inl`, `blocks_atLeastTwoRecurrenceEquiv_inr`,
  `chat1_recurrence`, `chat1_zero`, `chat1_one`, `chat1_two`, `chat1_three`,
  `card_atLeastTwoComps`, `card_atLeastTwoComps_of_pos`.
* Section 3 (`CFCx2.tex:215-229, 269`), Figure `\ref{Chat1ex}`:
  `atLeastTwoRecurrenceEquiv_seven_examples`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_04493

public section

/-! ### Private small-case and finset-image helpers -/

private lemma eq_single_one (c : Composition 1) : c = Composition.single 1 Nat.one_pos := by
  refine (Composition.eq_single_iff_length Nat.one_pos).mpr ?_
  have hpos := c.length_pos_of_pos Nat.one_pos
  have hle := c.length_le
  omega

private lemma eq_single_or_ones_two (c : Composition 2) :
    c = Composition.single 2 (by decide) ∨ c = Composition.ones 2 := by
  have hpos := c.length_pos_of_pos (by decide : 0 < 2)
  have hle := c.length_le
  have hlen : c.length = 1 ∨ c.length = 2 := by omega
  rcases hlen with h | h
  · exact Or.inl ((Composition.eq_single_iff_length (by decide)).mpr h)
  · exact Or.inr (Composition.eq_ones_iff_length.mpr h)

private lemma single_two_ne_ones_two :
    Composition.single 2 (by decide) ≠ Composition.ones 2 := by
  intro h
  have hlen := congrArg Composition.length h
  simp at hlen

private lemma image_blocks_filter_eq {n : ℕ} (P : Composition n → Prop) [DecidablePred P]
    (Q : List ℕ → Prop) [DecidablePred Q] (hPQ : ∀ c : Composition n, P c ↔ Q c.blocks) :
    (Finset.univ.filter P).image Composition.blocks =
      (Finset.univ.image (Composition.blocks (n := n))).filter Q := by
  ext l
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, rfl⟩, (hPQ c).mp hc⟩
  · rintro ⟨⟨c, rfl⟩, hQ⟩
    exact ⟨c, (hPQ c).mpr hQ, rfl⟩

private lemma comp_blocks_inj (n : ℕ) : Function.Injective (Composition.blocks (n := n)) :=
  fun _ _ h ↦ Composition.ext h

/-! ### Compositions with parts in `{1, 2}` -/

/-- Bijective recurrence `C_{12}(n - 1) ⊕ C_{12}(n - 2) ≃ C_{12}(n)` for `n ≥ 3`, appending part
`1` to compositions of `n - 1` and part `2` to compositions of `n - 2`. -/
def oneTwoRecurrenceEquiv {n : ℕ} (hn : 3 ≤ n) :
    OneTwoComp (n - 1) ⊕ OneTwoComp (n - 2) ≃ OneTwoComp n where
  toFun
    | Sum.inl c =>
      ⟨(snocComp c.1 1 Nat.one_pos).cast (by omega),
        (isOneTwoComposition_cast _ _).mpr
          (isOneTwoComposition_snocComp Nat.one_pos c.2 (Or.inl rfl))⟩
    | Sum.inr c =>
      ⟨(snocComp c.1 2 (by decide)).cast (by omega),
        (isOneTwoComposition_cast _ _).mpr
          (isOneTwoComposition_snocComp (by decide) c.2 (Or.inr rfl))⟩
  invFun c :=
    let hne : c.1.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c.1
    if h1 : c.1.blocks.getLast hne = 1 then
      let hlast : c.1.blocks.getLast? = some 1 :=
        (List.getLast?_eq_some_getLast hne).trans (congrArg some h1)
      Sum.inl ⟨dropLastOfLastEq c.1 hlast, isOneTwoComposition_dropLastOfLastEq c.2 hlast⟩
    else
      let h2 : c.1.blocks.getLast hne = 2 := by
        rcases (isOneTwoComposition_iff.mp c.2) _ (List.getLast_mem hne) with h | h
        · exact absurd h h1
        · exact h
      let hlast : c.1.blocks.getLast? = some 2 :=
        (List.getLast?_eq_some_getLast hne).trans (congrArg some h2)
      Sum.inr ⟨dropLastOfLastEq c.1 hlast, isOneTwoComposition_dropLastOfLastEq c.2 hlast⟩
  left_inv x := by
    rcases x with c | c
    · dsimp only
      split_ifs with h1
      · apply congrArg Sum.inl
        apply Subtype.ext
        apply Composition.ext
        rw [blocks_dropLastOfLastEq, Composition.cast_blocks, blocks_snocComp,
          List.dropLast_concat]
      · exfalso
        apply h1
        simp only [Composition.cast_blocks, blocks_snocComp, List.getLast_concat]
    · dsimp only
      split_ifs with h1
      · exfalso
        simp only [Composition.cast_blocks, blocks_snocComp, List.getLast_concat] at h1
        omega
      · apply congrArg Sum.inr
        apply Subtype.ext
        apply Composition.ext
        rw [blocks_dropLastOfLastEq, Composition.cast_blocks, blocks_snocComp,
          List.dropLast_concat]
  right_inv c := by
    dsimp only
    split_ifs with h1
    · apply Subtype.ext
      apply Composition.ext
      rw [Composition.cast_blocks, blocks_snocComp, blocks_dropLastOfLastEq]
      simpa [h1] using List.dropLast_concat_getLast (blocks_ne_nil_of_pos (by omega) c.1)
    · apply Subtype.ext
      apply Composition.ext
      rw [Composition.cast_blocks, blocks_snocComp, blocks_dropLastOfLastEq]
      have hne : c.1.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c.1
      have h2 : c.1.blocks.getLast hne = 2 := by
        rcases (isOneTwoComposition_iff.mp c.2) _ (List.getLast_mem hne) with h | h
        · exact absurd h h1
        · exact h
      simpa [h2] using List.dropLast_concat_getLast hne

/-- Block list of `oneTwoRecurrenceEquiv` on the left summand `Sum.inl c`. -/
@[simp]
theorem blocks_oneTwoRecurrenceEquiv_inl {n : ℕ} (hn : 3 ≤ n) (c : OneTwoComp (n - 1)) :
    (oneTwoRecurrenceEquiv hn (Sum.inl c)).1.blocks = c.1.blocks ++ [1] := by
  dsimp [oneTwoRecurrenceEquiv]
  rw [Composition.cast_blocks, blocks_snocComp]

/-- Block list of `oneTwoRecurrenceEquiv` on the right summand `Sum.inr c`. -/
@[simp]
theorem blocks_oneTwoRecurrenceEquiv_inr {n : ℕ} (hn : 3 ≤ n) (c : OneTwoComp (n - 2)) :
    (oneTwoRecurrenceEquiv hn (Sum.inr c)).1.blocks = c.1.blocks ++ [2] := by
  dsimp [oneTwoRecurrenceEquiv]
  rw [Composition.cast_blocks, blocks_snocComp]

/-- Recurrence relation `c_{12}(n) = c_{12}(n - 1) + c_{12}(n - 2)` for `n ≥ 3`. -/
theorem c12_recurrence {n : ℕ} (hn : 3 ≤ n) : c12 n = c12 (n - 1) + c12 (n - 2) := by
  rw [c12_eq_card_subtype, c12_eq_card_subtype, c12_eq_card_subtype,
    ← Fintype.card_congr (oneTwoRecurrenceEquiv hn), Fintype.card_sum]

/-- Base value `c_{12}(0) = 1` (the empty composition of `0`). -/
theorem c12_zero : c12 0 = 1 := by
  have huniv : oneTwoComps 0 = Finset.univ := by
    ext c
    simp [c.blocks_eq_nil.mpr rfl]
  rw [c12_def, huniv, Finset.card_univ, composition_card]
  rfl

/-- Base value `c_{12}(1) = 1`, witnessed by `(1)`. -/
theorem c12_one : c12 1 = 1 := by
  have hs : oneTwoComps 1 = {Composition.single 1 Nat.one_pos} := by
    ext c
    simp [eq_single_one c]
  rw [c12_def, hs, Finset.card_singleton]

/-- Base value `c_{12}(2) = 2`, witnessed by `(2)` and `(1, 1)`. -/
theorem c12_two : c12 2 = 2 := by
  have hs : oneTwoComps 2 = {Composition.single 2 (by decide), Composition.ones 2} := by
    ext c
    simp only [mem_oneTwoComps_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro _
      exact eq_single_or_ones_two c
    · rintro (rfl | rfl)
      · rw [isOneTwoComposition_iff, Composition.single_blocks]
        intro b hb
        simp only [List.mem_singleton] at hb
        exact Or.inr hb
      · rw [isOneTwoComposition_iff, Composition.ones_blocks]
        intro b hb
        exact Or.inl (List.eq_of_mem_replicate hb)
  rw [c12_def, hs, Finset.card_pair single_two_ne_ones_two]

/-- Closed-form formula `c_{12}(n) = F_{n + 1}` for all `n : ℕ`. -/
theorem c12_eq_fib_succ (n : ℕ) : c12 n = Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · simpa using c12_zero
    · simpa using c12_one
    · simp [c12_two, Nat.fib_add_two]
    · have hsub1 : k + 1 + 1 + 1 - 1 = k + 2 := by omega
      have hsub2 : k + 1 + 1 + 1 - 2 = k + 1 := by omega
      have hsum : k + 1 + 1 + 1 + 1 = (k + 2) + 2 := by omega
      rw [c12_recurrence (by omega), hsub1, hsub2, ih (k + 2) (by omega),
        ih (k + 1) (by omega), add_comm, hsum]
      exact (Nat.fib_add_two (n := k + 2)).symm

/-- For `n ≥ 1`, the count of `{1, 2}`-compositions of `n` is `F_{n + 1}`. -/
theorem card_oneTwoComps_of_one_le : ∀ n ≥ 1, c12 n = Nat.fib (n + 1) :=
  fun n _ ↦ c12_eq_fib_succ n

/-! ### Compositions with odd parts -/

/-- Bijective recurrence `C_o(n - 1) ⊕ C_o(n - 2) ≃ C_o(n)` for `n ≥ 3`, appending part `1` to
compositions of `n - 1` and increasing the final part of compositions of `n - 2` by `2`. -/
def oddRecurrenceEquiv {n : ℕ} (hn : 3 ≤ n) :
    OddComp (n - 1) ⊕ OddComp (n - 2) ≃ OddComp n where
  toFun
    | Sum.inl c =>
      ⟨(snocComp c.1 1 Nat.one_pos).cast (by omega),
        (isOddComposition_cast _ _).mpr
          (isOddComposition_snocComp Nat.one_pos c.2 (by decide))⟩
    | Sum.inr c =>
      ⟨(bumpLast (by omega) c.1 2).cast (by omega),
        (isOddComposition_cast _ _).mpr
          (isOddComposition_bumpLast_two (by omega) c.2)⟩
  invFun c :=
    let hne : c.1.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c.1
    if h1 : c.1.blocks.getLast hne = 1 then
      let hlast : c.1.blocks.getLast? = some 1 :=
        (List.getLast?_eq_some_getLast hne).trans (congrArg some h1)
      Sum.inl ⟨dropLastOfLastEq c.1 hlast, isOddComposition_dropLastOfLastEq c.2 hlast⟩
    else
      let hgt : 2 < c.1.blocks.getLast hne := by
        have hpos := c.1.blocks_pos (List.getLast_mem hne)
        obtain ⟨k, hk⟩ := (isOddComposition_iff.mp c.2) _ (List.getLast_mem hne)
        omega
      Sum.inr ⟨unbumpLast (by omega) c.1 2 hgt,
        isOddComposition_unbumpLast_two (by omega) c.2 hgt⟩
  left_inv x := by
    rcases x with c | c
    · dsimp only
      split_ifs with h1
      · apply congrArg Sum.inl
        apply Subtype.ext
        apply Composition.ext
        rw [blocks_dropLastOfLastEq, Composition.cast_blocks, blocks_snocComp,
          List.dropLast_concat]
      · exfalso
        apply h1
        simp only [Composition.cast_blocks, blocks_snocComp, List.getLast_concat]
    · dsimp only
      split_ifs with h1
      · exfalso
        have hne : c.1.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c.1
        have hpos := c.1.blocks_pos (List.getLast_mem hne)
        simp only [Composition.cast_blocks, blocks_bumpLast, List.getLast_concat] at h1
        omega
      · apply congrArg Sum.inr
        apply Subtype.ext
        apply Composition.ext
        have hne : c.1.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c.1
        simp only [blocks_unbumpLast, Composition.cast_blocks, blocks_bumpLast,
          List.dropLast_concat, List.getLast_concat]
        have hadd : c.1.blocks.getLast hne + 2 - 2 = c.1.blocks.getLast hne := by omega
        rw [hadd]
        exact List.dropLast_concat_getLast hne
  right_inv c := by
    dsimp only
    split_ifs with h1
    · apply Subtype.ext
      apply Composition.ext
      rw [Composition.cast_blocks, blocks_snocComp, blocks_dropLastOfLastEq]
      simpa [h1] using List.dropLast_concat_getLast (blocks_ne_nil_of_pos (by omega) c.1)
    · apply Subtype.ext
      apply Composition.ext
      have hne : c.1.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c.1
      have hpos := c.1.blocks_pos (List.getLast_mem hne)
      obtain ⟨k, hk⟩ := (isOddComposition_iff.mp c.2) _ (List.getLast_mem hne)
      have hgt : 2 < c.1.blocks.getLast hne := by omega
      simp only [Composition.cast_blocks, blocks_bumpLast, blocks_unbumpLast,
        List.dropLast_concat, List.getLast_concat]
      have hsub : c.1.blocks.getLast hne - 2 + 2 = c.1.blocks.getLast hne := by omega
      rw [hsub]
      exact List.dropLast_concat_getLast hne

/-- Block list of `oddRecurrenceEquiv` on the left summand `Sum.inl c`. -/
@[simp]
theorem blocks_oddRecurrenceEquiv_inl {n : ℕ} (hn : 3 ≤ n) (c : OddComp (n - 1)) :
    (oddRecurrenceEquiv hn (Sum.inl c)).1.blocks = c.1.blocks ++ [1] := by
  dsimp [oddRecurrenceEquiv]
  rw [Composition.cast_blocks, blocks_snocComp]

/-- Block list of `oddRecurrenceEquiv` on the right summand `Sum.inr c`. -/
@[simp]
theorem blocks_oddRecurrenceEquiv_inr {n : ℕ} (hn : 3 ≤ n) (c : OddComp (n - 2)) :
    (oddRecurrenceEquiv hn (Sum.inr c)).1.blocks =
      c.1.blocks.dropLast ++
        [c.1.blocks.getLast (blocks_ne_nil_of_pos (by omega) c.1) + 2] := by
  dsimp [oddRecurrenceEquiv]
  rw [Composition.cast_blocks, blocks_bumpLast]

/-- Recurrence relation `c_o(n) = c_o(n - 1) + c_o(n - 2)` for `n ≥ 3`. -/
theorem codd_recurrence {n : ℕ} (hn : 3 ≤ n) : codd n = codd (n - 1) + codd (n - 2) := by
  rw [codd_eq_card_subtype, codd_eq_card_subtype, codd_eq_card_subtype,
    ← Fintype.card_congr (oddRecurrenceEquiv hn), Fintype.card_sum]

/-- Empty-composition convention `c_o(0) = 1`. -/
theorem codd_zero : codd 0 = 1 := by
  have huniv : oddComps 0 = Finset.univ := by
    ext c
    simp [c.blocks_eq_nil.mpr rfl]
  rw [codd_def, huniv, Finset.card_univ, composition_card]
  rfl

/-- Base value `c_o(1) = 1`, witnessed by `(1)`. -/
theorem codd_one : codd 1 = 1 := by
  have hs : oddComps 1 = {Composition.single 1 Nat.one_pos} := by
    ext c
    simp [eq_single_one c]
  rw [codd_def, hs, Finset.card_singleton]

/-- Base value `c_o(2) = 1`, witnessed by `(1, 1)`. -/
theorem codd_two : codd 2 = 1 := by
  have hs : oddComps 2 = {Composition.ones 2} := by
    ext c
    simp only [mem_oddComps_iff, Finset.mem_singleton]
    constructor
    · intro hc
      rcases eq_single_or_ones_two c with rfl | rfl
      · exfalso
        have hodd : Odd 2 := (isOddComposition_iff.mp hc) 2 (by simp)
        exact absurd hodd (by decide)
      · rfl
    · rintro rfl
      rw [isOddComposition_iff, Composition.ones_blocks]
      intro b hb
      rw [List.eq_of_mem_replicate hb]
      decide
  rw [codd_def, hs, Finset.card_singleton]

/-- Closed-form formula `c_o(n) = F_n` for all `n ≥ 1`. -/
theorem card_oddComps {n : ℕ} (hn : 1 ≤ n) : codd n = Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · omega
    · simpa using codd_one
    · simpa using codd_two
    · have hsub1 : k + 1 + 1 + 1 - 1 = k + 2 := by omega
      have hsub2 : k + 1 + 1 + 1 - 2 = k + 1 := by omega
      have hsum : k + 1 + 1 + 1 = (k + 1) + 2 := by omega
      rw [codd_recurrence (by omega), hsub1, hsub2, ih (k + 2) (by omega) (by omega),
        ih (k + 1) (by omega) (by omega), add_comm, hsum]
      exact (Nat.fib_add_two (n := k + 1)).symm

/-! ### Compositions with parts at least `2` -/

/-- Bijective recurrence `C_{\hat{1}}(n - 1) ⊕ C_{\hat{1}}(n - 2) ≃ C_{\hat{1}}(n)` for `n ≥ 4`,
increasing the final part of compositions of `n - 1` by `1` and appending part `2` to
compositions of `n - 2`. -/
def atLeastTwoRecurrenceEquiv {n : ℕ} (hn : 4 ≤ n) :
    AtLeastTwoComp (n - 1) ⊕ AtLeastTwoComp (n - 2) ≃ AtLeastTwoComp n where
  toFun
    | Sum.inl c =>
      ⟨(bumpLast (by omega) c.1 1).cast (by omega),
        (isAtLeastTwoComposition_cast _ _).mpr
          (isAtLeastTwoComposition_bumpLast (by omega) c.2 1)⟩
    | Sum.inr c =>
      ⟨(snocComp c.1 2 (by decide)).cast (by omega),
        (isAtLeastTwoComposition_cast _ _).mpr
          (isAtLeastTwoComposition_snocComp (by decide) c.2 le_rfl)⟩
  invFun c :=
    let hne : c.1.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c.1
    if h2 : c.1.blocks.getLast hne = 2 then
      let hlast : c.1.blocks.getLast? = some 2 :=
        (List.getLast?_eq_some_getLast hne).trans (congrArg some h2)
      Sum.inr ⟨dropLastOfLastEq c.1 hlast,
        isAtLeastTwoComposition_dropLastOfLastEq c.2 hlast⟩
    else
      let hgt : 2 < c.1.blocks.getLast hne := by
        have hge := (isAtLeastTwoComposition_iff.mp c.2) _ (List.getLast_mem hne)
        omega
      Sum.inl ⟨unbumpLast (by omega) c.1 1 (by omega),
        isAtLeastTwoComposition_unbumpLast_one (by omega) c.2 hgt⟩
  left_inv x := by
    rcases x with c | c
    · dsimp only
      split_ifs with h2
      · exfalso
        have hne : c.1.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c.1
        have hge := (isAtLeastTwoComposition_iff.mp c.2) _ (List.getLast_mem hne)
        simp only [Composition.cast_blocks, blocks_bumpLast, List.getLast_concat] at h2
        omega
      · apply congrArg Sum.inl
        apply Subtype.ext
        apply Composition.ext
        have hne : c.1.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c.1
        simp only [blocks_unbumpLast, Composition.cast_blocks, blocks_bumpLast,
          List.dropLast_concat, List.getLast_concat]
        have hadd : c.1.blocks.getLast hne + 1 - 1 = c.1.blocks.getLast hne := by omega
        rw [hadd]
        exact List.dropLast_concat_getLast hne
    · dsimp only
      split_ifs with h2
      · apply congrArg Sum.inr
        apply Subtype.ext
        apply Composition.ext
        rw [blocks_dropLastOfLastEq, Composition.cast_blocks, blocks_snocComp,
          List.dropLast_concat]
      · exfalso
        apply h2
        simp only [Composition.cast_blocks, blocks_snocComp, List.getLast_concat]
  right_inv c := by
    dsimp only
    split_ifs with h2
    · apply Subtype.ext
      apply Composition.ext
      rw [Composition.cast_blocks, blocks_snocComp, blocks_dropLastOfLastEq]
      simpa [h2] using List.dropLast_concat_getLast (blocks_ne_nil_of_pos (by omega) c.1)
    · apply Subtype.ext
      apply Composition.ext
      have hne : c.1.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c.1
      have hge := (isAtLeastTwoComposition_iff.mp c.2) _ (List.getLast_mem hne)
      simp only [Composition.cast_blocks, blocks_bumpLast, blocks_unbumpLast,
        List.dropLast_concat, List.getLast_concat]
      have hsub : c.1.blocks.getLast hne - 1 + 1 = c.1.blocks.getLast hne := by omega
      rw [hsub]
      exact List.dropLast_concat_getLast hne

/-- Block list of `atLeastTwoRecurrenceEquiv` on the left summand `Sum.inl c`. -/
@[simp]
theorem blocks_atLeastTwoRecurrenceEquiv_inl {n : ℕ} (hn : 4 ≤ n)
    (c : AtLeastTwoComp (n - 1)) :
    (atLeastTwoRecurrenceEquiv hn (Sum.inl c)).1.blocks =
      c.1.blocks.dropLast ++
        [c.1.blocks.getLast (blocks_ne_nil_of_pos (by omega) c.1) + 1] := by
  dsimp [atLeastTwoRecurrenceEquiv]
  rw [Composition.cast_blocks, blocks_bumpLast]

/-- Block list of `atLeastTwoRecurrenceEquiv` on the right summand `Sum.inr c`. -/
@[simp]
theorem blocks_atLeastTwoRecurrenceEquiv_inr {n : ℕ} (hn : 4 ≤ n)
    (c : AtLeastTwoComp (n - 2)) :
    (atLeastTwoRecurrenceEquiv hn (Sum.inr c)).1.blocks = c.1.blocks ++ [2] := by
  dsimp [atLeastTwoRecurrenceEquiv]
  rw [Composition.cast_blocks, blocks_snocComp]

/-- Recurrence relation `c_{\hat{1}}(n) = c_{\hat{1}}(n - 1) + c_{\hat{1}}(n - 2)` for
`n ≥ 4`. -/
theorem chat1_recurrence {n : ℕ} (hn : 4 ≤ n) : chat1 n = chat1 (n - 1) + chat1 (n - 2) := by
  rw [chat1_eq_card_subtype, chat1_eq_card_subtype, chat1_eq_card_subtype,
    ← Fintype.card_congr (atLeastTwoRecurrenceEquiv hn), Fintype.card_sum]

/-- Empty-composition convention `c_{\hat{1}}(0) = 1`. -/
theorem chat1_zero : chat1 0 = 1 := by
  have huniv : atLeastTwoComps 0 = Finset.univ := by
    ext c
    simp [c.blocks_eq_nil.mpr rfl]
  rw [chat1_def, huniv, Finset.card_univ, composition_card]
  rfl

/-- Base value `c_{\hat{1}}(1) = 0`. -/
theorem chat1_one : chat1 1 = 0 := by
  have hemp : atLeastTwoComps 1 = ∅ := by
    ext c
    simp [eq_single_one c]
  rw [chat1_def, hemp, Finset.card_empty]

/-- Base value `c_{\hat{1}}(2) = 1`, witnessed by `(2)`. -/
theorem chat1_two : chat1 2 = 1 := by
  have hs : atLeastTwoComps 2 = {Composition.single 2 (by decide)} := by
    ext c
    simp only [mem_atLeastTwoComps_iff, Finset.mem_singleton]
    constructor
    · intro hc
      rcases eq_single_or_ones_two c with rfl | rfl
      · rfl
      · exfalso
        have h2 := (isAtLeastTwoComposition_iff.mp hc) 1 (by simp)
        omega
    · rintro rfl
      rw [isAtLeastTwoComposition_iff, Composition.single_blocks]
      simp
  rw [chat1_def, hs, Finset.card_singleton]

/-- Base value `c_{\hat{1}}(3) = 1`, witnessed by `(3)`. -/
theorem chat1_three : chat1 3 = 1 := by
  have hs : atLeastTwoComps 3 = {Composition.single 3 (by decide)} := by
    ext c
    simp only [mem_atLeastTwoComps_iff, Finset.mem_singleton]
    constructor
    · intro hc
      refine (Composition.eq_single_iff_length (by decide)).mpr ?_
      have hsum : ∑ _i : Fin c.length, 2 ≤ ∑ i : Fin c.length, c.blocksFun i :=
        Finset.sum_le_sum fun i _ ↦
          (isAtLeastTwoComposition_iff.mp hc) (c.blocksFun i) (c.blocksFun_mem_blocks i)
      rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, c.sum_blocksFun] at hsum
      have hpos := c.length_pos_of_pos (by decide : 0 < 3)
      omega
    · rintro rfl
      rw [isAtLeastTwoComposition_iff, Composition.single_blocks]
      simp
  rw [chat1_def, hs, Finset.card_singleton]

/-- Closed-form formula `c_{\hat{1}}(n) = F_{n - 1}` for all `n ≥ 2`. -/
theorem card_atLeastTwoComps {n : ℕ} (hn : 2 ≤ n) : chat1 n = Nat.fib (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | k
    · omega
    · omega
    · simpa using chat1_two
    · simpa using chat1_three
    · have hsub1 : k + 1 + 1 + 1 + 1 - 1 = k + 3 := by omega
      have hsub2 : k + 1 + 1 + 1 + 1 - 2 = k + 2 := by omega
      have h3 : k + 3 - 1 = k + 2 := by omega
      have h2 : k + 2 - 1 = k + 1 := by omega
      rw [chat1_recurrence (by omega), hsub1, hsub2,
        ih (k + 3) (by omega) (by omega), ih (k + 2) (by omega) (by omega),
        h3, h2, add_comm]
      exact (Nat.fib_add_two (n := k + 1)).symm

/-- Extended closed-form formula `c_{\hat{1}}(n) = F_{n - 1}` for all `n ≥ 1`. -/
theorem card_atLeastTwoComps_of_pos {n : ℕ} (hn : 1 ≤ n) : chat1 n = Nat.fib (n - 1) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | h2
  · simp [chat1_one]
  · exact card_atLeastTwoComps h2

/-! ### Concrete Section 2–3 examples and bijection figures -/

/-- Exact 8-element block-list set of `C_{12}(5)`. -/
theorem oneTwoComps_five_blocks :
    (oneTwoComps 5).image Composition.blocks =
      ({ [2, 2, 1], [2, 1, 2], [1, 2, 2], [2, 1, 1, 1], [1, 2, 1, 1], [1, 1, 2, 1],
         [1, 1, 1, 2], [1, 1, 1, 1, 1] } : Finset (List ℕ)) := by
  rw [oneTwoComps_def,
    image_blocks_filter_eq IsOneTwoComposition (fun l ↦ ∀ b ∈ l, b = 1 ∨ b = 2)
      (fun _ ↦ isOneTwoComposition_iff),
    composition_five_blocks]
  decide

/-- Concrete check `c_{12}(5) = 8`. -/
theorem c12_five_eq_eight : c12 5 = 8 := by
  rw [c12_def, ← Finset.card_image_of_injective (oneTwoComps 5) (comp_blocks_inj 5),
    oneTwoComps_five_blocks]
  decide

/-- Explicit image check of `oneTwoRecurrenceEquiv` for `n = 5` on all `3` elements of `C_{12}(3)`
and all `5` elements of `C_{12}(4)`. -/
theorem oneTwoRecurrenceEquiv_five_examples :
    (oneTwoRecurrenceEquiv (n := 5) (by omega)
        (Sum.inr ⟨compOfBlocks [2, 1] (by decide) (by decide), by simp⟩)).1.blocks =
      [2, 1, 2] ∧
    (oneTwoRecurrenceEquiv (n := 5) (by omega)
        (Sum.inr ⟨compOfBlocks [1, 2] (by decide) (by decide), by simp⟩)).1.blocks =
      [1, 2, 2] ∧
    (oneTwoRecurrenceEquiv (n := 5) (by omega)
        (Sum.inr ⟨compOfBlocks [1, 1, 1] (by decide) (by decide), by simp⟩)).1.blocks =
      [1, 1, 1, 2] ∧
    (oneTwoRecurrenceEquiv (n := 5) (by omega)
        (Sum.inl ⟨compOfBlocks [2, 2] (by decide) (by decide), by simp⟩)).1.blocks =
      [2, 2, 1] ∧
    (oneTwoRecurrenceEquiv (n := 5) (by omega)
        (Sum.inl ⟨compOfBlocks [2, 1, 1] (by decide) (by decide), by simp⟩)).1.blocks =
      [2, 1, 1, 1] ∧
    (oneTwoRecurrenceEquiv (n := 5) (by omega)
        (Sum.inl ⟨compOfBlocks [1, 2, 1] (by decide) (by decide), by simp⟩)).1.blocks =
      [1, 2, 1, 1] ∧
    (oneTwoRecurrenceEquiv (n := 5) (by omega)
        (Sum.inl ⟨compOfBlocks [1, 1, 2] (by decide) (by decide), by simp⟩)).1.blocks =
      [1, 1, 2, 1] ∧
    (oneTwoRecurrenceEquiv (n := 5) (by omega)
        (Sum.inl ⟨compOfBlocks [1, 1, 1, 1] (by decide) (by decide), by simp⟩)).1.blocks =
      [1, 1, 1, 1, 1] := by
  simp only [blocks_oneTwoRecurrenceEquiv_inr, blocks_oneTwoRecurrenceEquiv_inl,
    blocks_compOfBlocks, List.cons_append, List.nil_append, and_self]

/-- Exact 5-element block-list set of `C_o(5)`. -/
theorem oddComps_five_blocks :
    (oddComps 5).image Composition.blocks =
      ({ [5], [3, 1, 1], [1, 3, 1], [1, 1, 3], [1, 1, 1, 1, 1] } : Finset (List ℕ)) := by
  rw [oddComps_def,
    image_blocks_filter_eq IsOddComposition (fun l ↦ ∀ b ∈ l, b % 2 = 1)
      (fun _ ↦ by simp [isOddComposition_iff, Nat.odd_iff]),
    composition_five_blocks]
  decide

/-- Concrete check `c_o(5) = 5`. -/
theorem codd_five_eq_five : codd 5 = 5 := by
  rw [codd_def, ← Finset.card_image_of_injective (oddComps 5) (comp_blocks_inj 5),
    oddComps_five_blocks]
  decide

/-- Explicit image check of `oddRecurrenceEquiv` for `n = 6` on all `3` elements of `C_o(4)` and
all `5` elements of `C_o(5)`. -/
theorem oddRecurrenceEquiv_six_examples :
    (oddRecurrenceEquiv (n := 6) (by omega)
        (Sum.inr ⟨compOfBlocks [3, 1] (by decide) (by decide),
          by rw [isOddComposition_iff, blocks_compOfBlocks]; decide⟩)).1.blocks =
      [3, 3] ∧
    (oddRecurrenceEquiv (n := 6) (by omega)
        (Sum.inr ⟨compOfBlocks [1, 3] (by decide) (by decide),
          by rw [isOddComposition_iff, blocks_compOfBlocks]; decide⟩)).1.blocks =
      [1, 5] ∧
    (oddRecurrenceEquiv (n := 6) (by omega)
        (Sum.inr ⟨compOfBlocks [1, 1, 1, 1] (by decide) (by decide),
          by rw [isOddComposition_iff, blocks_compOfBlocks]; decide⟩)).1.blocks =
      [1, 1, 1, 3] ∧
    (oddRecurrenceEquiv (n := 6) (by omega)
        (Sum.inl ⟨compOfBlocks [5] (by decide) (by decide),
          by rw [isOddComposition_iff, blocks_compOfBlocks]; decide⟩)).1.blocks =
      [5, 1] ∧
    (oddRecurrenceEquiv (n := 6) (by omega)
        (Sum.inl ⟨compOfBlocks [3, 1, 1] (by decide) (by decide),
          by rw [isOddComposition_iff, blocks_compOfBlocks]; decide⟩)).1.blocks =
      [3, 1, 1, 1] ∧
    (oddRecurrenceEquiv (n := 6) (by omega)
        (Sum.inl ⟨compOfBlocks [1, 3, 1] (by decide) (by decide),
          by rw [isOddComposition_iff, blocks_compOfBlocks]; decide⟩)).1.blocks =
      [1, 3, 1, 1] ∧
    (oddRecurrenceEquiv (n := 6) (by omega)
        (Sum.inl ⟨compOfBlocks [1, 1, 3] (by decide) (by decide),
          by rw [isOddComposition_iff, blocks_compOfBlocks]; decide⟩)).1.blocks =
      [1, 1, 3, 1] ∧
    (oddRecurrenceEquiv (n := 6) (by omega)
        (Sum.inl ⟨compOfBlocks [1, 1, 1, 1, 1] (by decide) (by decide),
          by rw [isOddComposition_iff, blocks_compOfBlocks]; decide⟩)).1.blocks =
      [1, 1, 1, 1, 1, 1] := by
  simp only [blocks_oddRecurrenceEquiv_inr, blocks_oddRecurrenceEquiv_inl, blocks_compOfBlocks]
  decide

/-- Exact 3-element block-list set of `C_{\hat{1}}(5)`. -/
theorem atLeastTwoComps_five_blocks :
    (atLeastTwoComps 5).image Composition.blocks =
      ({ [5], [3, 2], [2, 3] } : Finset (List ℕ)) := by
  rw [atLeastTwoComps_def,
    image_blocks_filter_eq IsAtLeastTwoComposition (fun l ↦ ∀ b ∈ l, 2 ≤ b)
      (fun _ ↦ isAtLeastTwoComposition_iff),
    composition_five_blocks]
  decide

/-- Concrete check `c_{\hat{1}}(5) = 3`. -/
theorem chat1_five_eq_three : chat1 5 = 3 := by
  rw [chat1_def, ← Finset.card_image_of_injective (atLeastTwoComps 5) (comp_blocks_inj 5),
    atLeastTwoComps_five_blocks]
  decide

/-- Explicit image check of `atLeastTwoRecurrenceEquiv` for `n = 7` on all `3` elements of
`C_{\hat{1}}(5)` and all `5` elements of `C_{\hat{1}}(6)`. -/
theorem atLeastTwoRecurrenceEquiv_seven_examples :
    (atLeastTwoRecurrenceEquiv (n := 7) (by omega)
        (Sum.inr ⟨compOfBlocks [5] (by decide) (by decide), by simp⟩)).1.blocks =
      [5, 2] ∧
    (atLeastTwoRecurrenceEquiv (n := 7) (by omega)
        (Sum.inr ⟨compOfBlocks [3, 2] (by decide) (by decide), by simp⟩)).1.blocks =
      [3, 2, 2] ∧
    (atLeastTwoRecurrenceEquiv (n := 7) (by omega)
        (Sum.inr ⟨compOfBlocks [2, 3] (by decide) (by decide), by simp⟩)).1.blocks =
      [2, 3, 2] ∧
    (atLeastTwoRecurrenceEquiv (n := 7) (by omega)
        (Sum.inl ⟨compOfBlocks [6] (by decide) (by decide), by simp⟩)).1.blocks =
      [7] ∧
    (atLeastTwoRecurrenceEquiv (n := 7) (by omega)
        (Sum.inl ⟨compOfBlocks [4, 2] (by decide) (by decide), by simp⟩)).1.blocks =
      [4, 3] ∧
    (atLeastTwoRecurrenceEquiv (n := 7) (by omega)
        (Sum.inl ⟨compOfBlocks [3, 3] (by decide) (by decide), by simp⟩)).1.blocks =
      [3, 4] ∧
    (atLeastTwoRecurrenceEquiv (n := 7) (by omega)
        (Sum.inl ⟨compOfBlocks [2, 4] (by decide) (by decide), by simp⟩)).1.blocks =
      [2, 5] ∧
    (atLeastTwoRecurrenceEquiv (n := 7) (by omega)
        (Sum.inl ⟨compOfBlocks [2, 2, 2] (by decide) (by decide), by simp⟩)).1.blocks =
      [2, 2, 3] := by
  simp only [blocks_atLeastTwoRecurrenceEquiv_inr, blocks_atLeastTwoRecurrenceEquiv_inl,
    blocks_compOfBlocks]
  decide

end

end Papers.arxiv_2509_04493
