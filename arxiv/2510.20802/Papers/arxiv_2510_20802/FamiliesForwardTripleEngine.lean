module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, T. Devini de Mel, "A
   Classification of Long-Refinement Graphs for Colour Refinement", arXiv:2510.20802,
   https://arxiv.org/abs/2510.20802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20802.FamiliesForward

/-!
# Triple-Block `(0 1 1)^k` Peeling Cascade and Observation 3.3

This module proves `ValidLRString`, `IsLongRefinement`, and `degreeSet = {2, 3}` for the three
`(0 1 1)^k` infinite string families (`evenLR23_5`, `evenLR23_6`, `oddLR23_5`), completes the
forward verification of all `11` `{2, 3}` string families (`isEvenLR23String_spec`,
`isOddLR23String_spec`, `isLR23String_spec`), and proves **Observation 3.3**
(`obs_infinite_degreeSets_with_three`, `main.tex:515-521`) via `coneOverEven5` under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

/-! ### `repeatWord` indexing helpers -/

theorem repeatWord3_length (k : ℕ) (a₀ a₁ a₂ : LRSymbol) :
    (repeatWord k [a₀, a₁, a₂]).length = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repeatWord_succ, ih]; omega

theorem repeatWord3_getElem (k : ℕ) (a₀ a₁ a₂ : LRSymbol) (i : ℕ) (hi : i < 3 * k) :
    (repeatWord k [a₀, a₁, a₂])[i]'(by rw [repeatWord3_length]; exact hi) =
      if i % 3 = 0 then a₀ else if i % 3 = 1 then a₁ else a₂ := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    simp only [repeatWord_succ, getElem_append_cases, List.length_cons, List.length_nil]
    split_ifs with hlt h0 h1 h0 h1
    · have : i = 0 := by omega
      subst this; rfl
    · have : i = 1 := by omega
      subst this; rfl
    · have : i = 2 := by omega
      subst this; rfl
    · rw [ih (i - 3) (by omega)]
      have hm : (i - 3) % 3 = 0 := by omega
      simp [hm]
    · rw [ih (i - 3) (by omega)]
      have hm : (i - 3) % 3 = 1 := by omega
      simp [hm]
    · rw [ih (i - 3) (by omega)]
      have hm0 : (i - 3) % 3 ≠ 0 := by omega
      have hm1 : (i - 3) % 3 ≠ 1 := by omega
      simp [hm0, hm1]

private lemma getElem?_repeatWord3_append (k : ℕ) (a₀ a₁ a₂ : LRSymbol) (xs : List LRSymbol)
    (i : ℕ) :
    (repeatWord k [a₀, a₁, a₂] ++ xs)[i]? =
      if i < 3 * k then
        some (if i % 3 = 0 then a₀ else if i % 3 = 1 then a₁ else a₂)
      else xs[i - 3 * k]? := by
  rw [List.getElem?_append, repeatWord3_length]
  by_cases h₁ : i < 3 * k
  · simp only [h₁, ↓reduceIte]
    rw [List.getElem?_eq_getElem (by rw [repeatWord3_length]; exact h₁),
      repeatWord3_getElem k a₀ a₁ a₂ i h₁]
  · simp only [h₁, ↓reduceIte]

private lemma eq_getElem?_repeatWord3_append {k : ℕ} {a₀ a₁ a₂ : LRSymbol} {xs : List LRSymbol}
    {i : ℕ} {c : LRSymbol}
    (h0 : i < 3 * k → i % 3 = 0 → a₀ = c)
    (h1 : i < 3 * k → i % 3 = 1 → a₁ = c)
    (h2 : i < 3 * k → i % 3 = 2 → a₂ = c)
    (hr : 3 * k ≤ i → xs[i - 3 * k]? = some c) :
    (repeatWord k [a₀, a₁, a₂] ++ xs)[i]? = some c := by
  rw [getElem?_repeatWord3_append]
  split_ifs with hk hm0 hm1
  · exact congrArg some (h0 hk hm0)
  · exact congrArg some (h1 hk hm1)
  · exact congrArg some (h2 hk (by omega))
  · exact hr (Nat.le_of_not_lt hk)

/-! ### Word specifications for `evenLR23_5`, `evenLR23_6`, `oddLR23_5`, and fixed strings -/

theorem evenLR23_1_wordSpec :
    EvenStringSpec evenLR23_1 6 4 5 (fun i ↦
      if i = 0 then .S else if i = 1 then .d0 else if i = 4 ∨ i = 5 then .X else .d1) where
  len_eq := rfl
  getElem?_eq := by decide
  ha2 := by decide
  hab := by decide
  hb := by decide
  sym_zero := rfl
  sym_no_S i hi0 hi := by revert hi0; revert i hi; decide
  sym_a := rfl
  sym_b := rfl
  sym_no_X := by decide
  sym_no_sing := by decide

private theorem mkOddWord6Spec (w : List LRSymbol) (isPos : ℕ) (sym : ℕ → LRSymbol)
    (hlen : w.length = 6) (his : isPos < 6)
    (hget : ∀ i < 6, w[i]? = some (sym i))
    (hS0 : sym 0 = .S) (hnoS : ∀ i < 6, 0 < i → sym i ≠ .S)
    (ha : (sym 4).isX = true) (hb : (sym 5).isX = true)
    (hnoX : ∀ i < 6, i ≠ 4 → i ≠ 5 → (sym i).isX = false)
    (hsing : (sym isPos).hasSing = true)
    (hnoSing : ∀ i < 6, i ≠ isPos → (sym i).hasSing = false) :
    OddStringSpec w 6 4 5 isPos sym where
  len_eq := hlen
  getElem?_eq := hget
  ha2 := by decide
  hab := by decide
  hb := by decide
  his := his
  sym_zero := hS0
  sym_no_S i hi0 hi := hnoS i hi hi0
  sym_a := ha
  sym_b := hb
  sym_no_X := hnoX
  sym_sing := hsing
  sym_no_sing := hnoSing

theorem oddLR23_1_wordSpec :
    OddStringSpec oddLR23_1 6 4 5 1 (fun i ↦
      if i = 0 then .S else if i = 1 then .d1_2 else if i = 4 ∨ i = 5 then .X else .d1) :=
  mkOddWord6Spec oddLR23_1 1 _ rfl (by decide) (by decide) rfl (by decide) rfl rfl (by decide)
    rfl (by decide)

theorem oddLR23_2_base_wordSpec :
    OddStringSpec oddLR23_2_base 5 2 4 4 (fun i ↦
      if i = 0 then .S else if i = 1 then .d0 else if i = 2 then .X
      else if i = 3 then .d1 else .X2) where
  len_eq := rfl
  getElem?_eq := by decide
  ha2 := by decide
  hab := by decide
  hb := by decide
  his := by decide
  sym_zero := rfl
  sym_no_S i hi0 hi := by revert hi0; revert i hi; decide
  sym_a := rfl
  sym_b := rfl
  sym_no_X := by decide
  sym_sing := rfl
  sym_no_sing := by decide

theorem oddLR23_3_base_wordSpec :
    OddStringSpec oddLR23_3_base 6 4 5 5 (fun i ↦
      if i = 0 then .S else if i = 3 then .d0 else if i = 4 then .X
      else if i = 5 then .X2 else .d1) :=
  mkOddWord6Spec oddLR23_3_base 5 _ rfl (by decide) (by decide) rfl (by decide) rfl rfl (by decide)
    rfl (by decide)

theorem evenLR23_1_valid : ValidLRString evenLR23_1 := evenLR23_1_wordSpec.valid
theorem oddLR23_1_valid : ValidLRString oddLR23_1 := oddLR23_1_wordSpec.valid
theorem oddLR23_2_base_valid : ValidLRString oddLR23_2_base := oddLR23_2_base_wordSpec.valid
theorem oddLR23_3_base_valid : ValidLRString oddLR23_3_base := oddLR23_3_base_wordSpec.valid

/-- Explicit symbol lookup for `evenLR23_5 k` (`N = 9k + 9`, `a = 6k + 6`, `b = 6k + 7`,
`c = 3k + 5`). -/
@[expose] def evenLR23_5_sym (k i : ℕ) : LRSymbol :=
  if i = 0 then .S
  else if i = 6 * k + 6 ∨ i = 6 * k + 7 then .X
  else if i = 1 ∨ (4 ≤ i ∧ i ≤ 3 * k + 4 ∧ (3 * k + 4 - i) % 3 = 0) ∨
      (3 * k + 5 ≤ i ∧ i ≤ 6 * k + 5 ∧ (i - (3 * k + 5)) % 3 = 0) ∨
      (6 * k + 8 ≤ i ∧ (9 * k + 8 - i) % 3 = 0) then .d0
  else .d1

theorem evenLR23_5_sym_eq_ite (k i : ℕ) :
    evenLR23_5_sym k i =
      if i = 0 then .S
      else if i = 6 * k + 6 ∨ i = 6 * k + 7 then .X
      else if i = 1 ∨ (4 ≤ i ∧ i ≤ 3 * k + 4 ∧ (3 * k + 4 - i) % 3 = 0) ∨
          (3 * k + 5 ≤ i ∧ i ≤ 6 * k + 5 ∧ (i - (3 * k + 5)) % 3 = 0) ∨
          (6 * k + 8 ≤ i ∧ (9 * k + 8 - i) % 3 = 0) then .d0
      else .d1 := rfl

theorem evenLR23_5_wordSpec (k : ℕ) :
    EvenStringSpec (evenLR23_5 k) (9 * k + 9) (6 * k + 6) (6 * k + 7) (evenLR23_5_sym k) where
  len_eq := by simp [evenLR23_5_eq_word, repeatWord3_length]; omega
  getElem?_eq i hi := by
    simp only [evenLR23_5_eq_word, List.append_assoc, List.cons_append, List.nil_append]
    repeat' first
      | refine eq_getElem?_cons (fun _ ↦ ?_) (fun _ ↦ ?_)
      | refine eq_getElem?_repeatWord3_append (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_)
          (fun _ ↦ ?_)
    all_goals (dsimp only [evenLR23_5_sym]; split_ifs <;> first | rfl | omega)
  ha2 := by omega
  hab := by omega
  hb := by omega
  sym_zero := by simp [evenLR23_5_sym]
  sym_no_S i hi0 hi := by
    dsimp [evenLR23_5_sym]; split_ifs <;> first | omega | decide
  sym_a := by
    dsimp only [evenLR23_5_sym]; split_ifs <;> first | rfl | contradiction | omega
  sym_b := by
    dsimp only [evenLR23_5_sym]; split_ifs <;> first | rfl | contradiction | omega
  sym_no_X i hi ha hb := by
    simp only [evenLR23_5_sym, LRSymbol.isX_eq_cases]; split_ifs <;> first | rfl | omega
  sym_no_sing i hi := by dsimp [evenLR23_5_sym]; split_ifs <;> rfl

/-- Explicit symbol lookup for `evenLR23_6 k` (`N = 9k + 9`, `a = 6k + 4`, `b = 6k + 6`,
`c = 3k + 2`). -/
@[expose] def evenLR23_6_sym (k i : ℕ) : LRSymbol :=
  if i = 0 then .S
  else if i = 6 * k + 4 ∨ i = 6 * k + 6 then .X
  else if i = 6 * k + 5 ∨ (1 ≤ i ∧ i ≤ 3 * k + 1 ∧ (3 * k + 1 - i) % 3 = 0) ∨
      (3 * k + 2 ≤ i ∧ i ≤ 6 * k + 2 ∧ (i - (3 * k + 2)) % 3 = 0) ∨
      (6 * k + 8 ≤ i ∧ (9 * k + 8 - i) % 3 = 0) then .d0
  else .d1

theorem evenLR23_6_sym_eq_ite (k i : ℕ) :
    evenLR23_6_sym k i =
      if i = 0 then .S
      else if i = 6 * k + 4 ∨ i = 6 * k + 6 then .X
      else if i = 6 * k + 5 ∨ (1 ≤ i ∧ i ≤ 3 * k + 1 ∧ (3 * k + 1 - i) % 3 = 0) ∨
          (3 * k + 2 ≤ i ∧ i ≤ 6 * k + 2 ∧ (i - (3 * k + 2)) % 3 = 0) ∨
          (6 * k + 8 ≤ i ∧ (9 * k + 8 - i) % 3 = 0) then .d0
      else .d1 := rfl

theorem evenLR23_6_wordSpec (k : ℕ) :
    EvenStringSpec (evenLR23_6 k) (9 * k + 9) (6 * k + 4) (6 * k + 6) (evenLR23_6_sym k) where
  len_eq := by simp [evenLR23_6_eq_word, repeatWord3_length]; omega
  getElem?_eq i hi := by
    simp only [evenLR23_6_eq_word, List.append_assoc, List.cons_append, List.nil_append]
    repeat' first
      | refine eq_getElem?_cons (fun _ ↦ ?_) (fun _ ↦ ?_)
      | refine eq_getElem?_repeatWord3_append (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_)
          (fun _ ↦ ?_)
    all_goals (dsimp only [evenLR23_6_sym]; split_ifs <;> first | rfl | omega)
  ha2 := by omega
  hab := by omega
  hb := by omega
  sym_zero := by simp [evenLR23_6_sym]
  sym_no_S i hi0 hi := by
    dsimp [evenLR23_6_sym]; split_ifs <;> first | omega | decide
  sym_a := by
    dsimp only [evenLR23_6_sym]; split_ifs <;> first | rfl | contradiction | omega
  sym_b := by
    dsimp only [evenLR23_6_sym]; split_ifs <;> first | rfl | contradiction | omega
  sym_no_X i hi ha hb := by
    simp only [evenLR23_6_sym, LRSymbol.isX_eq_cases]; split_ifs <;> first | rfl | omega
  sym_no_sing i hi := by dsimp [evenLR23_6_sym]; split_ifs <;> rfl

/-- Explicit symbol lookup for `oddLR23_5 k` (`N = 9k + 7`, `a = 6k + 3`, `b = 6k + 5`,
`i_s = 6k + 4`, `c = 3k + 2`). -/
@[expose] def oddLR23_5_sym (k i : ℕ) : LRSymbol :=
  if i = 0 then .S
  else if i = 6 * k + 3 ∨ i = 6 * k + 5 then .X
  else if i = 6 * k + 4 then .d1_2
  else if (1 ≤ i ∧ i ≤ 3 * k + 1 ∧ (3 * k + 1 - i) % 3 = 0) ∨
      (3 * k + 2 ≤ i ∧ i ≤ 6 * k + 2 ∧ (i - (3 * k + 2)) % 3 = 0) ∨
      (6 * k + 6 ≤ i ∧ (9 * k + 6 - i) % 3 = 0) then .d0
  else .d1

theorem oddLR23_5_sym_eq_ite (k i : ℕ) :
    oddLR23_5_sym k i =
      if i = 0 then .S
      else if i = 6 * k + 3 ∨ i = 6 * k + 5 then .X
      else if i = 6 * k + 4 then .d1_2
      else if (1 ≤ i ∧ i ≤ 3 * k + 1 ∧ (3 * k + 1 - i) % 3 = 0) ∨
          (3 * k + 2 ≤ i ∧ i ≤ 6 * k + 2 ∧ (i - (3 * k + 2)) % 3 = 0) ∨
          (6 * k + 6 ≤ i ∧ (9 * k + 6 - i) % 3 = 0) then .d0
      else .d1 := rfl

theorem oddLR23_5_wordSpec (k : ℕ) :
    OddStringSpec (oddLR23_5 k) (9 * k + 7) (6 * k + 3) (6 * k + 5) (6 * k + 4)
      (oddLR23_5_sym k) where
  len_eq := by simp [oddLR23_5_eq_word, repeatWord3_length]; omega
  getElem?_eq i hi := by
    simp only [oddLR23_5_eq_word, List.append_assoc, List.cons_append, List.nil_append]
    repeat' first
      | refine eq_getElem?_cons (fun _ ↦ ?_) (fun _ ↦ ?_)
      | refine eq_getElem?_repeatWord3_append (fun _ _ ↦ ?_) (fun _ _ ↦ ?_) (fun _ _ ↦ ?_)
          (fun _ ↦ ?_)
    all_goals (dsimp only [oddLR23_5_sym]; split_ifs <;> first | rfl | omega)
  ha2 := by omega
  hab := by omega
  hb := by omega
  his := by omega
  sym_zero := by simp [oddLR23_5_sym]
  sym_no_S i hi0 hi := by
    dsimp [oddLR23_5_sym]; split_ifs <;> first | omega | decide
  sym_a := by
    dsimp only [oddLR23_5_sym]; split_ifs <;> first | rfl | contradiction | omega
  sym_b := by
    dsimp only [oddLR23_5_sym]; split_ifs <;> first | rfl | contradiction | omega
  sym_no_X i hi ha hb := by
    simp only [oddLR23_5_sym, LRSymbol.isX_eq_cases]; split_ifs <;> first | rfl | omega
  sym_sing := by simp only [oddLR23_5_sym,
    LRSymbol.hasSing_eq_cases]; split_ifs <;> first | rfl | omega
  sym_no_sing i hi hne := by
    simp only [oddLR23_5_sym, LRSymbol.hasSing_eq_cases]; simp only [hne,
      ↓reduceIte]; split_ifs <;> rfl

/-! ### Unified `(0 1 1)^k` triple-peeling engine (`tripleD`, `tripleE`, `peel_c6_triple_chain`) -/

/-- Degree-`2` union block at block `m` (`0 ≤ m ≤ k + 1`): `X_ex ∪ ⋃_{j = m}^k c6 c c (3j)`
(equals `X_ex` at `m = k + 1`). -/
@[expose] def LRTemplate.tripleD (T : LRTemplate) (X_ex : Finset (LRVertex T)) (c k m : ℕ) :
    Finset (LRVertex T) :=
  X_ex ∪ (Icc m k).biUnion (fun j ↦ T.c6 c c (3 * j))

theorem LRTemplate.tripleD_eq_union (T : LRTemplate) (X_ex : Finset (LRVertex T)) (c k m : ℕ) :
    T.tripleD X_ex c k m = X_ex ∪ (Icc m k).biUnion (fun j ↦ T.c6 c c (3 * j)) := rfl

/-- Degree-`3` pair indices remaining at block `m` (`0 ≤ m ≤ k`), parameterized by `r = 3 * m` or
`3 * m + 1` or `3 * m + 2`: pair indices outside `(range r)` `c6`s, outside `xp`, and outside all
`3 * j` (`m ≤ j ≤ k`). -/
@[expose] def LRTemplate.tripleEIdx (T : LRTemplate) (xp : Option ℕ) (c k m r : ℕ) : Finset ℕ :=
  (range T.nP).filter (fun i ↦
    (i + r < c ∨ (c + r ≤ i ∧ i + r < T.nP)) ∧
    xp ≠ some i ∧
    ∀ j, m ≤ j → j ≤ k → i ≠ c - 1 - 3 * j ∧ i ≠ c + 3 * j ∧ i ≠ T.nP - 1 - 3 * j)

theorem LRTemplate.tripleEIdx_eq_filter (T : LRTemplate) (xp : Option ℕ) (c k m r : ℕ) :
    T.tripleEIdx xp c k m r =
      (range T.nP).filter (fun i ↦
        (i + r < c ∨ (c + r ≤ i ∧ i + r < T.nP)) ∧
        xp ≠ some i ∧
        ∀ j, m ≤ j → j ≤ k →
          i ≠ c - 1 - 3 * j ∧ i ≠ c + 3 * j ∧ i ≠ T.nP - 1 - 3 * j) := rfl

/-- Remaining degree-`3` vertex set at sub-round `(m, r)`. -/
@[expose] def LRTemplate.tripleE (T : LRTemplate) (xp : Option ℕ) (c k m r : ℕ) :
    Finset (LRVertex T) :=
  (T.tripleEIdx xp c k m r).biUnion T.pSet

theorem LRTemplate.tripleE_eq_biUnion (T : LRTemplate) (xp : Option ℕ) (c k m r : ℕ) :
    T.tripleE xp c k m r = (T.tripleEIdx xp c k m r).biUnion T.pSet := rfl

/-- Partition at round `3 * m + 1` (`0 ≤ m ≤ k`). -/
@[expose] def LRTemplate.triplePart (T : LRTemplate) (X_ex : Finset (LRVertex T)) (xp : Option ℕ)
    (c k m : ℕ) : Finset (Finset (LRVertex T)) :=
  insert (T.tripleD X_ex c k m)
    (insert (T.tripleE xp c k m (3 * m)) ((range (3 * m)).image (T.c6 c c)))

/-- Bundle of invariant hypotheses for a `(0 1 1)^k` template `T` with extra degree-`2` atom
`X_ex` (`T.pSet 1` in `E5`, `T.pSet (T.a + 1)` in `E6`, `T.singSet s0` in `O5`). -/
structure TriplePeelSpec (T : LRTemplate) (X_ex : Finset (LRVertex T)) (xp : Option ℕ)
    (c k : ℕ) : Prop where
  ha2 : 2 ≤ T.a
  hab : T.a < T.b
  hb : T.b < T.nP
  hc_eq : c = T.a - T.ell
  hc_ge : 3 * k + 2 ≤ c
  hell_gt : 3 * k < T.ell
  k22_zero : ∀ i j, T.k22 i j = false
  X_nonempty : X_ex.Nonempty
  xp_ne_zero : xp ≠ some 0
  X_disj_pSet : ∀ i < T.nP, xp ≠ some i → Disjoint X_ex (T.pSet i)
  xp_not_c6 : ∀ r ≤ 3 * k, xp ≠ some (c - 1 - r) ∧ xp ≠ some (c + r) ∧ xp ≠ some (T.nP - 1 - r)
  X_zero_c6 : ∀ r ≤ 3 * k, classDeg T.toGraph X_ex (T.c6 c c r) = some 0 ∧
    classDeg T.toGraph (T.c6 c c r) X_ex = some 0
  X_self_zero : classDeg T.toGraph X_ex X_ex = some 0
  univ_eq0 : (univ : Finset (LRVertex T)) = T.tripleD X_ex c k 0 ∪ T.tripleE xp c k 0 0
  deg_D0 : ∀ x ∈ T.tripleD X_ex c k 0, T.toGraph.degree x = 2
  deg_E0 : ∀ x ∈ T.tripleE xp c k 0 0, T.toGraph.degree x = 3
  degInto_E0_D0 : ∀ x ∈ T.tripleE xp c k 0 0, degInto T.toGraph (T.tripleD X_ex c k 0) x = 1
  intr_c6_zero : T.intr (c - 1) = false ∧ T.intr c = false ∧ T.intr (T.nP - 1) = true
  intr_c6_mod : ∀ r, 1 ≤ r → r ≤ 3 * k →
    T.intr (c - 1 - r) = decide (r % 3 ≠ 0) ∧
    T.intr (c + r) = decide (r % 3 ≠ 0) ∧
    T.intr (T.nP - 1 - r) = decide (r % 3 ≠ 0)

private lemma TriplePeelSpec.tripleD_split {T : LRTemplate} {X_ex : Finset (LRVertex T)}
    {xp : Option ℕ} {c k : ℕ} (hs : TriplePeelSpec T X_ex xp c k) {m : ℕ} (hm : m ≤ k) :
    T.tripleD X_ex c k m = T.c6 c c (3 * m) ∪ T.tripleD X_ex c k (m + 1) ∧
    Disjoint (T.c6 c c (3 * m)) (T.tripleD X_ex c k (m + 1)) := by
  have ha2 := hs.ha2; have hab := hs.hab; have hb := hs.hb
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hc_ge := hs.hc_ge; have hell_gt := hs.hell_gt; have hc_eq := hs.hc_eq
  have hIcc : Icc m k = insert m (Icc (m + 1) k) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  refine ⟨by simp only [LRTemplate.tripleD, hIcc, biUnion_insert]; ac_rfl, ?_⟩
  refine disjoint_union_right.2 ⟨?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hs.xp_not_c6 (3 * m) (by omega)
    exact disjoint_union_left.2
      ⟨(hs.X_disj_pSet _ (by omega) h1).symm,
       disjoint_union_left.2 ⟨(hs.X_disj_pSet _ (by omega) h2).symm,
         (hs.X_disj_pSet _ (by omega) h3).symm⟩⟩
  · refine (disjoint_biUnion_right _ _ _).2 fun j hj ↦ ?_
    rw [mem_Icc] at hj
    simp only [LRTemplate.c6_eq_union]
    refine disjoint_union_left.2 ⟨?_, disjoint_union_left.2 ⟨?_, ?_⟩⟩ <;>
      refine disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
        disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩

private lemma TriplePeelSpec.tripleE_split1 {T : LRTemplate} {X_ex : Finset (LRVertex T)}
    {xp : Option ℕ} {c k : ℕ} (hs : TriplePeelSpec T X_ex xp c k) {m : ℕ} (hm : m < k) :
    T.tripleE xp c k m (3 * m) = T.c6 c c (3 * m + 1) ∪ T.tripleE xp c k m (3 * m + 2) ∧
    Disjoint (T.c6 c c (3 * m + 1)) (T.tripleE xp c k m (3 * m + 2)) := by
  have ha2 := hs.ha2; have hab := hs.hab; have hb := hs.hb
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hc_ge := hs.hc_ge; have hell_gt := hs.hell_gt; have hc_eq := hs.hc_eq
  obtain ⟨nx1, nx2, nx3⟩ := hs.xp_not_c6 (3 * m + 1) (by omega)
  refine ⟨?_, (disjoint_biUnion_right _ _ _).2 fun i hi ↦ ?_⟩
  · ext x
    simp only [LRTemplate.tripleE, LRTemplate.tripleEIdx, LRTemplate.c6_eq_union, mem_union,
      mem_biUnion,
      mem_filter, mem_range]
    constructor
    · rintro ⟨i, ⟨hi, hbound, hxp, hnj⟩, hxi⟩
      have hnm := hnj m le_rfl (by omega)
      by_cases e1 : i = c - 1 - (3 * m + 1)
      · exact Or.inl (Or.inl (e1 ▸ hxi))
      · by_cases e2 : i = c + (3 * m + 1)
        · exact Or.inl (Or.inr (Or.inl (e2 ▸ hxi)))
        · by_cases e3 : i = T.nP - 1 - (3 * m + 1)
          · exact Or.inl (Or.inr (Or.inr (e3 ▸ hxi)))
          · exact Or.inr ⟨i, ⟨hi, by omega, hxp, hnj⟩, hxi⟩
    · rintro ((hxi | hxi | hxi) | ⟨i, ⟨hi, hbound, hxp, hnj⟩, hxi⟩)
      · exact ⟨c - 1 - (3 * m + 1), ⟨by omega, Or.inl (by omega), nx1,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hxi⟩
      · exact ⟨c + (3 * m + 1), ⟨by omega, Or.inr ⟨by omega, by omega⟩, nx2,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hxi⟩
      · exact ⟨T.nP - 1 - (3 * m + 1), ⟨by omega, Or.inr ⟨by omega, by omega⟩, nx3,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hxi⟩
      · exact ⟨i, ⟨hi, by omega, hxp, hnj⟩, hxi⟩
  · simp only [LRTemplate.tripleEIdx, mem_filter, mem_range] at hi
    obtain ⟨_, hbound, _, _⟩ := hi
    exact disjoint_union_left.2 ⟨T.pSet_disjoint (by omega),
      disjoint_union_left.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩

private lemma TriplePeelSpec.tripleE_split2 {T : LRTemplate} {X_ex : Finset (LRVertex T)}
    {xp : Option ℕ} {c k : ℕ} (hs : TriplePeelSpec T X_ex xp c k) {m : ℕ} (hm : m < k) :
    T.tripleE xp c k m (3 * m + 2) =
      T.c6 c c (3 * m + 2) ∪ T.tripleE xp c k (m + 1) (3 * (m + 1)) ∧
    Disjoint (T.c6 c c (3 * m + 2)) (T.tripleE xp c k (m + 1) (3 * (m + 1))) := by
  have ha2 := hs.ha2; have hab := hs.hab; have hb := hs.hb
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hc_ge := hs.hc_ge; have hell_gt := hs.hell_gt; have hc_eq := hs.hc_eq
  obtain ⟨nx1, nx2, nx3⟩ := hs.xp_not_c6 (3 * m + 2) (by omega)
  refine ⟨?_, (disjoint_biUnion_right _ _ _).2 fun i hi ↦ ?_⟩
  · ext x
    simp only [LRTemplate.tripleE, LRTemplate.tripleEIdx, LRTemplate.c6_eq_union, mem_union,
      mem_biUnion,
      mem_filter, mem_range]
    constructor
    · rintro ⟨i, ⟨hi, hbound, hxp, hnj⟩, hxi⟩
      by_cases e1 : i = c - 1 - (3 * m + 2)
      · exact Or.inl (Or.inl (e1 ▸ hxi))
      · by_cases e2 : i = c + (3 * m + 2)
        · exact Or.inl (Or.inr (Or.inl (e2 ▸ hxi)))
        · by_cases e3 : i = T.nP - 1 - (3 * m + 2)
          · exact Or.inl (Or.inr (Or.inr (e3 ▸ hxi)))
          · exact Or.inr ⟨i, ⟨hi, by omega, hxp, fun j hj1 hj2 ↦ hnj j (by omega) hj2⟩, hxi⟩
    · rintro ((hxi | hxi | hxi) | ⟨i, ⟨hi, hbound, hxp, hnj⟩, hxi⟩)
      · exact ⟨c - 1 - (3 * m + 2), ⟨by omega, Or.inl (by omega), nx1,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hxi⟩
      · exact ⟨c + (3 * m + 2), ⟨by omega, Or.inr ⟨by omega, by omega⟩, nx2,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hxi⟩
      · exact ⟨T.nP - 1 - (3 * m + 2), ⟨by omega, Or.inr ⟨by omega, by omega⟩, nx3,
          fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩, hxi⟩
      · refine ⟨i, ⟨hi, by omega, hxp, fun j hj1 hj2 ↦ ?_⟩, hxi⟩
        by_cases hjm : j = m
        · subst hjm; exact ⟨by omega, by omega, by omega⟩
        · exact hnj j (by omega) hj2
  · simp only [LRTemplate.tripleEIdx, mem_filter, mem_range] at hi
    obtain ⟨_, hbound, _, _⟩ := hi
    exact disjoint_union_left.2 ⟨T.pSet_disjoint (by omega),
      disjoint_union_left.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩

private lemma TriplePeelSpec.c6_zero_into_E {T : LRTemplate} {X_ex : Finset (LRVertex T)}
    {xp : Option ℕ} {c k : ℕ} (hs : TriplePeelSpec T X_ex xp c k) {m r : ℕ} (hm : m ≤ k)
    (hr : r < 3 * m) :
    classDeg T.toGraph (T.c6 c c r) (T.tripleE xp c k m (3 * m)) = some 0 ∧
    ∀ x ∈ T.tripleE xp c k m (3 * m), degInto T.toGraph (T.c6 c c r) x = 0 := by
  have ha2 := hs.ha2; have hab := hs.hab; have hb := hs.hb
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hc_ge := hs.hc_ge; have hell_gt := hs.hell_gt; have hc_eq := hs.hc_eq
  have hp_zero : ∀ i ∈ T.tripleEIdx xp c k m (3 * m),
      classDeg T.toGraph (T.pSet i) (T.c6 c c r) = some 0 ∧
      classDeg T.toGraph (T.c6 c c r) (T.pSet i) = some 0 := by
    intro i hi
    simp only [LRTemplate.tripleEIdx, mem_filter, mem_range] at hi
    obtain ⟨hiP, hbound, _, hnj⟩ := hi
    have hnm := hnj m le_rfl hm
    have z1 := T.classDeg_pSet_c6_zero hs.ha2 hs.hab hs.hb (d := c) (c := c) (m := r) (j := i)
      (by omega) (by omega) le_rfl (by omega) hiP (by omega)
      (hs.k22_zero _ _) (hs.k22_zero _ _) (hs.k22_zero _ _)
    have g1 := T.classDeg_pSet_k22 hs.ha2 hs.hab (i := c - 1 - r) (j := i)
      (by omega) hiP (by omega) (by omega) (by omega)
    have g2 := T.classDeg_pSet_k22 hs.ha2 hs.hab (i := c + r) (j := i)
      (by omega) hiP (by omega) (by omega) (by omega)
    have g3 := T.classDeg_pSet_k22 hs.ha2 hs.hab (i := T.nP - 1 - r) (j := i)
      (by omega) hiP (by omega) (by omega) (by omega)
    rw [hs.k22_zero, Bool.toNat_false, mul_zero] at g1 g2 g3
    exact ⟨z1, classDeg_union_left g1 (classDeg_union_left g2 g3)⟩
  have hpw : (T.tripleEIdx xp c k m (3 * m) : Set ℕ).PairwiseDisjoint T.pSet :=
    fun _ _ _ _ hne ↦ T.pSet_disjoint hne
  refine ⟨classDeg_eq_some_iff.2 ⟨(T.pSet_nonempty (m := c - 1 - r) (by omega)).mono
      (subset_union_left (s₂ := _)), fun u hu ↦ ?_⟩, fun x hx ↦ ?_⟩
  · dsimp [LRTemplate.tripleE]
    rw [degInto_biUnion _ _ hpw]
    exact sum_eq_zero fun i hi ↦ (classDeg_eq_some_iff.1 (hp_zero i hi).2).2 u hu
  · obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 hx
    exact (classDeg_eq_some_iff.1 (hp_zero i hi).1).2 x hxi

private lemma TriplePeelSpec.peeled_partition_univ {T : LRTemplate} {X_ex : Finset (LRVertex T)}
    {xp : Option ℕ} {c k : ℕ} (hs : TriplePeelSpec T X_ex xp c k) :
    ∀ m ≤ k,
      let P_m := (range (3 * m)).biUnion (T.c6 c c)
      (univ : Finset (LRVertex T)) = P_m ∪ (T.tripleD X_ex c k m ∪ T.tripleE xp c k m (3 * m)) ∧
      Disjoint P_m (T.tripleD X_ex c k m ∪ T.tripleE xp c k m (3 * m)) ∧
      Disjoint (T.tripleD X_ex c k m) (T.tripleE xp c k m (3 * m)) := by
  have ha2 := hs.ha2; have hab := hs.hab; have hb := hs.hb
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hc_ge := hs.hc_ge; have hell_gt := hs.hell_gt; have hc_eq := hs.hc_eq
  have hdisj_DE : ∀ m ≤ k, Disjoint (T.tripleD X_ex c k m) (T.tripleE xp c k m (3 * m)) := by
    intro m hm
    refine disjoint_union_left.2 ⟨(disjoint_biUnion_right _ _ _).2 fun i hi ↦ ?_,
      (disjoint_biUnion_left _ _ _).2 fun j hj ↦ (disjoint_biUnion_right _ _ _).2 fun i hi ↦ ?_⟩
    · simp only [LRTemplate.tripleEIdx, mem_filter] at hi
      exact hs.X_disj_pSet i (mem_range.1 hi.1) hi.2.2.1
    · simp only [LRTemplate.tripleEIdx, mem_filter] at hi
      rw [mem_Icc] at hj
      have hnj := hi.2.2.2 j hj.1 hj.2
      exact disjoint_union_left.2 ⟨T.pSet_disjoint hnj.1.symm,
        disjoint_union_left.2 ⟨T.pSet_disjoint hnj.2.1.symm, T.pSet_disjoint hnj.2.2.symm⟩⟩
  have hdisj_P : ∀ m ≤ k,
      Disjoint ((range (3 * m)).biUnion (T.c6 c c))
        (T.tripleD X_ex c k m ∪ T.tripleE xp c k m (3 * m)) := by
    intro m hm
    refine (disjoint_biUnion_left _ _ _).2 fun r hr ↦ disjoint_union_right.2 ⟨?_, ?_⟩
    · rw [mem_range] at hr
      obtain ⟨nx1, nx2, nx3⟩ := hs.xp_not_c6 r (by omega)
      refine disjoint_union_right.2 ⟨disjoint_union_left.2
        ⟨(hs.X_disj_pSet _ (by omega) nx1).symm,
         disjoint_union_left.2 ⟨(hs.X_disj_pSet _ (by omega) nx2).symm,
           (hs.X_disj_pSet _ (by omega) nx3).symm⟩⟩,
        (disjoint_biUnion_right _ _ _).2 fun j hj ↦ ?_⟩
      rw [mem_Icc] at hj
      exact disjoint_union_left.2
        ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
          disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩,
         disjoint_union_left.2
          ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
            disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩,
           disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
            disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩⟩⟩
    · rw [mem_range] at hr
      refine (disjoint_biUnion_right _ _ _).2 fun i hi ↦ ?_
      simp only [LRTemplate.tripleEIdx, mem_filter] at hi
      have hb_i := hi.2.1
      exact disjoint_union_left.2 ⟨T.pSet_disjoint (by omega),
        disjoint_union_left.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩
  intro m hm
  refine ⟨?_, hdisj_P m hm, hdisj_DE m hm⟩
  induction m with
  | zero => simp [hs.univ_eq0]
  | succ m' ih =>
    have hu := ih (by omega)
    rw [(hs.tripleD_split (m := m') (by omega)).1, (hs.tripleE_split1 (m := m') (by omega)).1,
      (hs.tripleE_split2 (m := m') (by omega)).1] at hu
    have hr3 : range (3 * (m' + 1)) =
        insert (3 * m' + 2) (insert (3 * m' + 1) (insert (3 * m') (range (3 * m')))) := by
      ext r; simp only [mem_range, mem_insert]; omega
    rw [hr3, biUnion_insert, biUnion_insert, biUnion_insert, hu]
    ac_rfl

private lemma TriplePeelSpec.step_D {T : LRTemplate} {X_ex : Finset (LRVertex T)}
    {xp : Option ℕ} {c k : ℕ} (hs : TriplePeelSpec T X_ex xp c k) {m : ℕ} (hm : m ≤ k)
    {Prev : Finset (LRVertex T)}
    (hst : CRStepState T.toGraph (3 * m + 1) Prev (T.tripleE xp c k m (3 * m)))
    (hπ : colorPartition T.toGraph (3 * m + 1) = T.triplePart X_ex xp c k m) :
    CRStepState T.toGraph (3 * m + 2) (T.c6 c c (3 * m)) (T.tripleD X_ex c k (m + 1)) ∧
      colorPartition T.toGraph (3 * m + 2) =
        insert (T.c6 c c (3 * m)) (insert (T.tripleD X_ex c k (m + 1))
          (insert (T.tripleE xp c k m (3 * m)) ((range (3 * m)).image (T.c6 c c)))) := by
  have ha2 := hs.ha2; have hab := hs.hab; have hb := hs.hb
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hc_ge := hs.hc_ge; have hell_gt := hs.hell_gt; have hc_eq := hs.hc_eq
  set P_m := (range (3 * m)).biUnion (T.c6 c c)
  set D_m := T.tripleD X_ex c k m
  set E_m := T.tripleE xp c k m (3 * m)
  obtain ⟨huniv, hd_P, hd_DE⟩ := hs.peeled_partition_univ m hm
  have hdeg_sum : ∀ x : LRVertex T,
      T.toGraph.degree x = degInto T.toGraph P_m x + degInto T.toGraph D_m x +
        degInto T.toGraph E_m x := fun x ↦ by
    rw [← degInto_univ, huniv, degInto_union hd_P, degInto_union hd_DE, Nat.add_assoc]
  have hpw_c6 : ((range (3 * m)) : Set ℕ).PairwiseDisjoint (T.c6 c c) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [mem_coe, mem_range] at hr₁ hr₂
    exact disjoint_union_left.2
      ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
        disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩,
       disjoint_union_left.2
        ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
          disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩,
         disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
          disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩⟩⟩
  have hD_sub0 : D_m ⊆ T.tripleD X_ex c k 0 :=
    union_subset_union_right
      (biUnion_subset.2 fun j hj ↦
        subset_biUnion_of_mem (fun j ↦ T.c6 c c (3 * j))
          (Icc_subset_Icc_left (Nat.zero_le m) hj))
  have hE_sub0 : E_m ⊆ T.tripleE xp c k 0 0 := by
    refine biUnion_subset.2 fun i hi ↦ subset_biUnion_of_mem _ ?_
    simp only [LRTemplate.tripleEIdx, mem_filter, mem_range] at hi ⊢
    refine ⟨hi.1, by omega, hi.2.2.1, fun j _ hjk ↦ ?_⟩
    by_cases hjm : m ≤ j
    · exact hi.2.2.2 j hjm hjk
    · exact ⟨by omega, by omega, by omega⟩
  have hc6_self0 : ∀ r ≤ 3 * k, 1 ≤ r → r % 3 = 0 →
      classDeg T.toGraph (T.c6 c c r) (T.c6 c c r) = some 0 := by
    intro r hr1 hr2 hmod
    obtain ⟨i1, i2, i3⟩ := hs.intr_c6_mod r hr2 hr1
    simp only [hmod, ne_eq, not_true_eq_false, decide_false] at i1 i2 i3
    have hd1 : Disjoint (T.pSet (c - 1 - r)) (T.pSet (c + r) ∪ T.pSet (T.nP - 1 - r)) :=
      disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
    have hd2 : Disjoint (T.pSet (c + r)) (T.pSet (T.nP - 1 - r)) := T.pSet_disjoint (by omega)
    have f : ∀ p, (p = c - 1 - r ∨ p = c + r ∨ p = T.nP - 1 - r) →
        classDeg T.toGraph (T.pSet p) (T.c6 c c r) = some 0 := by
      intro p hp
      have g1 : classDeg T.toGraph (T.pSet p) (T.pSet (c - 1 - r)) = some 0 := by
        rcases hp with rfl | rfl | rfl
        · simpa [i1] using T.classDeg_pSet_self hs.ha2 hs.hab (i := c - 1 - r) (by omega)
        · have g := T.classDeg_pSet_k22 hs.ha2 hs.hab (i := c + r) (j := c - 1 - r)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          rwa [hs.k22_zero, Bool.toNat_false, mul_zero] at g
        · have g := T.classDeg_pSet_k22 hs.ha2 hs.hab (i := T.nP - 1 - r) (j := c - 1 - r)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          rwa [hs.k22_zero, Bool.toNat_false, mul_zero] at g
      have g2 : classDeg T.toGraph (T.pSet p) (T.pSet (c + r)) = some 0 := by
        rcases hp with rfl | rfl | rfl
        · have g := T.classDeg_pSet_k22 hs.ha2 hs.hab (i := c - 1 - r) (j := c + r)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          rwa [hs.k22_zero, Bool.toNat_false, mul_zero] at g
        · simpa [i2] using T.classDeg_pSet_self hs.ha2 hs.hab (i := c + r) (by omega)
        · have g := T.classDeg_pSet_k22 hs.ha2 hs.hab (i := T.nP - 1 - r) (j := c + r)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          rwa [hs.k22_zero, Bool.toNat_false, mul_zero] at g
      have g3 : classDeg T.toGraph (T.pSet p) (T.pSet (T.nP - 1 - r)) = some 0 := by
        rcases hp with rfl | rfl | rfl
        · have g := T.classDeg_pSet_k22 hs.ha2 hs.hab (i := c - 1 - r) (j := T.nP - 1 - r)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          rwa [hs.k22_zero, Bool.toNat_false, mul_zero] at g
        · have g := T.classDeg_pSet_k22 hs.ha2 hs.hab (i := c + r) (j := T.nP - 1 - r)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          rwa [hs.k22_zero, Bool.toNat_false, mul_zero] at g
        · simpa [i3] using T.classDeg_pSet_self hs.ha2 hs.hab (i := T.nP - 1 - r) (by omega)
      simp only [LRTemplate.c6_eq_union]
      simpa using classDeg_union_right hd1 g1 (classDeg_union_right hd2 g2 g3)
    exact classDeg_union_left (f _ (Or.inl rfl))
      (classDeg_union_left (f _ (Or.inr (Or.inl rfl))) (f _ (Or.inr (Or.inr rfl))))
  have hc6_far : ∀ r₁ r₂, r₁ ≤ 3 * k → r₂ ≤ 3 * k → r₁ + 2 ≤ r₂ ∨ r₂ + 2 ≤ r₁ →
      classDeg T.toGraph (T.c6 c c r₁) (T.c6 c c r₂) = some 0 := by
    intro r₁ r₂ hr₁ hr₂ hfar
    have z1 := T.classDeg_pSet_c6_zero hs.ha2 hs.hab hs.hb (d := c) (c := c) (m := r₂)
      (j := c - 1 - r₁) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
      (hs.k22_zero _ _) (hs.k22_zero _ _) (hs.k22_zero _ _)
    have z2 := T.classDeg_pSet_c6_zero hs.ha2 hs.hab hs.hb (d := c) (c := c) (m := r₂)
      (j := c + r₁) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
      (hs.k22_zero _ _) (hs.k22_zero _ _) (hs.k22_zero _ _)
    have z3 := T.classDeg_pSet_c6_zero hs.ha2 hs.hab hs.hb (d := c) (c := c) (m := r₂)
      (j := T.nP - 1 - r₁) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
      (hs.k22_zero _ _) (hs.k22_zero _ _) (hs.k22_zero _ _)
    exact classDeg_union_left z1 (classDeg_union_left z2 z3)
  -- `c6 c c (3 * m)` has `classDeg _ E_m = some 1` via complement!
  have hdA : classDeg T.toGraph (T.c6 c c (3 * m)) E_m = some 1 := by
    refine classDeg_eq_some_iff.2 ⟨(T.pSet_nonempty (m := c - 1 - 3 * m) (by omega)).mono
      (subset_union_left (s₂ := _)), fun x hx ↦ ?_⟩
    have hxD : x ∈ D_m := by
      dsimp only [D_m]; rw [(hs.tripleD_split hm).1]; exact mem_union_left _ hx
    have htot := hs.deg_D0 x (hD_sub0 hxD)
    have hsum := hdeg_sum x
    have hPD : degInto T.toGraph P_m x + degInto T.toGraph D_m x = 1 := by
      dsimp only [D_m]
      rw [(hs.tripleD_split hm).1, degInto_union (hs.tripleD_split hm).2]
      have hDnext : degInto T.toGraph (T.tripleD X_ex c k (m + 1)) x = 0 := by
        rw [LRTemplate.tripleD, degInto_union ((disjoint_biUnion_right _ _ _).2 fun j hj ↦ by
          rw [mem_Icc] at hj
          obtain ⟨n1, n2, n3⟩ := hs.xp_not_c6 (3 * j) (by omega)
          exact disjoint_union_right.2 ⟨hs.X_disj_pSet _ (by omega) n1,
            disjoint_union_right.2 ⟨hs.X_disj_pSet _ (by omega) n2,
              hs.X_disj_pSet _ (by omega) n3⟩⟩)]
        have zX := (classDeg_eq_some_iff.1 (hs.X_zero_c6 (3 * m) (by omega)).2).2 x hx
        have zJ : degInto T.toGraph ((Icc (m + 1) k).biUnion (fun j ↦ T.c6 c c (3 * j))) x = 0 := by
          rw [degInto_biUnion _ _ (fun j₁ hj₁ j₂ hj₂ hne ↦ by
            rw [mem_coe, mem_Icc] at hj₁ hj₂
            exact disjoint_union_left.2
              ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
                disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
                  T.pSet_disjoint (by omega)⟩⟩,
               disjoint_union_left.2
                ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
                  disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
                    T.pSet_disjoint (by omega)⟩⟩,
                 disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
                  disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
                    T.pSet_disjoint (by omega)⟩⟩⟩⟩)]
          exact sum_eq_zero fun j hj ↦ (classDeg_eq_some_iff.1
            (hc6_far (3 * m) (3 * j) (by omega) (by have := (mem_Icc.1 hj).2; omega)
              (by have := (mem_Icc.1 hj).1; omega))).2 x hx
        omega
      by_cases hm0 : m = 0
      · subst hm0
        have hP0 : degInto T.toGraph P_m x = 0 := by simp [P_m]
        have hc60_bal := T.isBalancedWrt_c6_self hs.ha2 hs.hab hs.hb 0 0 (Or.inl rfl)
          (by omega) (by omega) (by omega) (fun _ _ _ _ _ ↦ hs.k22_zero _ _)
          (Or.inl ⟨rfl, rfl, hs.hc_eq ▸ hs.intr_c6_zero.1, hs.hc_eq ▸ hs.intr_c6_zero.2.1,
            hs.intr_c6_zero.2.2⟩)
        have hp_end : classDeg T.toGraph (T.pSet (T.nP - 1)) (T.c6 c c 0) = some 1 := by
          have hd1 : Disjoint (T.pSet (c - 1)) (T.pSet c ∪ T.pSet (T.nP - 1)) :=
            disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
          have hd2 : Disjoint (T.pSet c) (T.pSet (T.nP - 1)) := T.pSet_disjoint (by omega)
          have g1 := T.classDeg_pSet_k22 hs.ha2 hs.hab (i := T.nP - 1) (j := c - 1)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          have g2 := T.classDeg_pSet_k22 hs.ha2 hs.hab (i := T.nP - 1) (j := c)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [hs.k22_zero, Bool.toNat_false, mul_zero] at g1 g2
          have g3 : classDeg T.toGraph (T.pSet (T.nP - 1)) (T.pSet (T.nP - 1)) = some 1 := by
            simpa [hs.intr_c6_zero.2.2] using
              T.classDeg_pSet_self hs.ha2 hs.hab (i := T.nP - 1) (by omega)
          simp only [LRTemplate.c6_eq_union]; simp only [Nat.sub_zero, Nat.add_zero]
          simpa using classDeg_union_right hd1 g1 (classDeg_union_right hd2 g2 g3)
        obtain ⟨_, d0, fd0⟩ := isBalancedWrt_iff.1 (by simpa [← hs.hc_eq] using hc60_bal)
        obtain ⟨⟨u, hu⟩, fu⟩ := classDeg_eq_some_iff.1 hp_end
        have hd0_1 : d0 = 1 :=
          (fd0 u (mem_union_right _ (mem_union_right _ hu))).symm.trans (fu u hu)
        have hx1 : degInto T.toGraph (T.c6 c c 0) x = 1 :=
          (fd0 x (by simpa using hx)).trans hd0_1
        simp only [Nat.mul_zero] at hDnext ⊢; omega
      · have hself0 := (classDeg_eq_some_iff.1
          (hc6_self0 (3 * m) (by omega) (by omega) (Nat.mul_mod_right 3 m))).2 x hx
        have hP1 : degInto T.toGraph P_m x = 1 := by
          have hr_split : range (3 * m) = insert (3 * m - 1) (range (3 * m - 1)) := by
            ext r; simp only [mem_range, mem_insert]; omega
          dsimp [P_m]
          rw [hr_split, biUnion_insert,
            degInto_union ((disjoint_biUnion_right _ _ _).2 fun r hr ↦ by
            rw [mem_range] at hr
            exact hpw_c6 (mem_range.2 (by omega)) (mem_range.2 (by omega)) (by omega))]
          have g_adj := (classDeg_eq_some_iff.1
            (T.classDeg_c6_consec_one hs.ha2 hs.hab hs.hb (d := c) (c := c) (k := 3 * m)
              (m := 3 * m - 1) (by omega) (by omega) (by omega) (by omega) le_rfl (by omega)
              (Or.inr (by omega)) (fun _ _ _ _ _ ↦ hs.k22_zero _ _))).2 x hx
          have g_rest : degInto T.toGraph ((range (3 * m - 1)).biUnion (T.c6 c c)) x = 0 := by
            rw [degInto_biUnion _ _ (hpw_c6.subset fun _ hr ↦ mem_coe.2 (mem_range.2
              (by have := mem_range.1 (mem_coe.1 hr); omega)))]
            exact sum_eq_zero fun r hr ↦ (classDeg_eq_some_iff.1
              (hc6_far (3 * m) r (by omega) (by rw [mem_range] at hr; omega)
                (by rw [mem_range] at hr; omega))).2 x hx
          omega
        omega
    omega
  -- `tripleD X_ex c k (m + 1)` has `classDeg _ E_m = some 2` via complement!
  have hdB : classDeg T.toGraph (T.tripleD X_ex c k (m + 1)) E_m = some 2 := by
    refine classDeg_eq_some_iff.2 ⟨hs.X_nonempty.mono subset_union_left, fun x hx ↦ ?_⟩
    have hxD : x ∈ D_m := by
      dsimp only [D_m]; rw [(hs.tripleD_split hm).1]; exact mem_union_right _ hx
    have htot := hs.deg_D0 x (hD_sub0 hxD)
    have hsum := hdeg_sum x
    have hP0 : degInto T.toGraph P_m x = 0 := by
      dsimp [P_m]; rw [degInto_biUnion _ _ hpw_c6]
      refine sum_eq_zero fun r hr ↦ ?_
      rw [mem_range] at hr
      rcases mem_union.1 hx with hxX | hxJ
      · exact (classDeg_eq_some_iff.1 (hs.X_zero_c6 r (by omega)).1).2 x hxX
      · obtain ⟨j, hj, hxj⟩ := mem_biUnion.1 hxJ
        rw [mem_Icc] at hj
        exact (classDeg_eq_some_iff.1
          (hc6_far (3 * j) r (by omega) (by omega) (by omega))).2 x hxj
    have hD0 : degInto T.toGraph D_m x = 0 := by
      dsimp [D_m, LRTemplate.tripleD]
      rw [degInto_union ((disjoint_biUnion_right _ _ _).2 fun j hj ↦ by
        rw [mem_Icc] at hj
        obtain ⟨n1, n2, n3⟩ := hs.xp_not_c6 (3 * j) (by omega)
        exact disjoint_union_right.2 ⟨hs.X_disj_pSet _ (by omega) n1,
          disjoint_union_right.2 ⟨hs.X_disj_pSet _ (by omega) n2,
            hs.X_disj_pSet _ (by omega) n3⟩⟩)]
      have hpwJ : ((Icc m k) : Set ℕ).PairwiseDisjoint (fun j ↦ T.c6 c c (3 * j)) := by
        intro j₁ hj₁ j₂ hj₂ hne
        rw [mem_coe, mem_Icc] at hj₁ hj₂
        exact disjoint_union_left.2
          ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
            disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩,
           disjoint_union_left.2
            ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
              disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
                T.pSet_disjoint (by omega)⟩⟩,
             disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
              disjoint_union_right.2 ⟨T.pSet_disjoint (by omega),
                T.pSet_disjoint (by omega)⟩⟩⟩⟩
      rw [degInto_biUnion _ _ hpwJ]
      rcases mem_union.1 hx with hxX | hxJ
      · have z1 := (classDeg_eq_some_iff.1 hs.X_self_zero).2 x hxX
        have z2 : ∑ j ∈ Icc m k, degInto T.toGraph (T.c6 c c (3 * j)) x = 0 :=
          sum_eq_zero fun j hj ↦ (classDeg_eq_some_iff.1
            (hs.X_zero_c6 (3 * j) (by rw [mem_Icc] at hj; omega)).1).2 x hxX
        omega
      · obtain ⟨j₀, hj₀, hxj₀⟩ := mem_biUnion.1 hxJ
        rw [mem_Icc] at hj₀
        have z1 := (classDeg_eq_some_iff.1 (hs.X_zero_c6 (3 * j₀) (by omega)).2).2 x hxj₀
        have z2 : ∑ j ∈ Icc m k, degInto T.toGraph (T.c6 c c (3 * j)) x = 0 :=
          sum_eq_zero fun j hj ↦ by
            rw [mem_Icc] at hj
            by_cases hjj : j = j₀
            · subst hjj
              exact (classDeg_eq_some_iff.1
                (hc6_self0 (3 * j) (by omega) (by omega) (Nat.mul_mod_right 3 j))).2 x hxj₀
            · exact (classDeg_eq_some_iff.1
                (hc6_far (3 * j₀) (3 * j) (by omega) (by omega) (by omega))).2 x hxj₀
        omega
    omega
  -- `E_m` is balanced wrt `E_m` (`some 2`) via complement!
  have hbalE : IsBalancedWrt T.toGraph E_m E_m := by
    have hEne : E_m.Nonempty :=
      (T.pSet_nonempty (m := 0) (by omega)).mono
        (subset_biUnion_of_mem T.pSet (mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega),
          hs.xp_ne_zero, fun j _ _ ↦ ⟨by omega, by omega, by omega⟩⟩))
    refine isBalancedWrt_iff.2 ⟨hEne, 2, fun x hx ↦ ?_⟩
    have htot := hs.deg_E0 x (hE_sub0 hx)
    have hsum := hdeg_sum x
    have hP0 : degInto T.toGraph P_m x = 0 := by
      dsimp [P_m]; rw [degInto_biUnion _ _ hpw_c6]
      exact sum_eq_zero fun r hr ↦ (hs.c6_zero_into_E hm (mem_range.1 hr)).2 x hx
    have hD1 : degInto T.toGraph D_m x = 1 := by
      have hD0_eq : T.tripleD X_ex c k 0 = (range m).biUnion (fun j ↦ T.c6 c c (3 * j)) ∪ D_m := by
        dsimp [D_m, LRTemplate.tripleD]
        have hI : Icc 0 k = range m ∪ Icc m k := by
          ext j; simp only [mem_Icc, zero_le, true_and, mem_union, mem_range]; omega
        rw [hI, union_biUnion]; ac_rfl
      have hdisj_m : Disjoint ((range m).biUnion (fun j ↦ T.c6 c c (3 * j))) D_m := by
        refine (disjoint_biUnion_left _ _ _).2 fun j hj ↦ ?_
        rw [mem_range] at hj
        exact disjoint_of_subset_left
          (subset_biUnion_of_mem (T.c6 c c) (mem_range.2 (by omega)))
          (disjoint_union_right.1 hd_P).1
      have hsub_P : (range m).biUnion (fun j ↦ T.c6 c c (3 * j)) ⊆ P_m := by
        refine biUnion_subset.2 fun j hj ↦ ?_
        rw [mem_range] at hj
        exact subset_biUnion_of_mem (T.c6 c c) (mem_range.2 (by omega))
      have h0_left : degInto T.toGraph ((range m).biUnion (fun j ↦ T.c6 c c (3 * j))) x = 0 := by
        have := degInto_union (G := T.toGraph)
          (A := (range m).biUnion (fun j ↦ T.c6 c c (3 * j)))
          (B := P_m \ (range m).biUnion (fun j ↦ T.c6 c c (3 * j))) disjoint_sdiff_self_right x
        rw [union_sdiff_of_subset hsub_P] at this
        omega
      have hd0_x := hs.degInto_E0_D0 x (hE_sub0 hx)
      rw [hD0_eq, degInto_union hdisj_m] at hd0_x
      omega
    omega
  have hDm_mem : D_m ∈ colorPartition T.toGraph (3 * m + 1) := by
    rw [hπ]; exact mem_insert_self _ _
  obtain ⟨hsn, hπn⟩ := hst.symm.next hDm_mem (hs.tripleD_split hm).1 (hs.tripleD_split hm).2
    hdA hdB (by decide) (fun X hX hXne ↦ by
      rw [hπ, LRTemplate.triplePart, mem_insert, mem_insert, mem_image] at hX
      rcases hX with rfl | rfl | ⟨r, hr, rfl⟩
      · exact absurd rfl hXne
      · exact hbalE
      · exact isBalancedWrt_of_classDeg_some (hs.c6_zero_into_E hm (mem_range.1 hr)).1)
  refine ⟨hsn, ?_⟩
  have hDm_not : D_m ∉ insert E_m ((range (3 * m)).image (T.c6 c c)) := by
    simp only [mem_insert, mem_image, mem_range, not_or, not_exists, not_and]
    obtain ⟨ux, hux⟩ := hs.X_nonempty
    have huxD : ux ∈ D_m := subset_union_left hux
    refine ⟨fun e ↦ ?_, fun r hr e ↦ ?_⟩
    · have huxE : ux ∈ E_m := e ▸ huxD
      exact Finset.disjoint_left.1 hd_DE huxD huxE
    · have hux_r : ux ∈ T.c6 c c r := e ▸ huxD
      exact Finset.disjoint_left.1 (disjoint_union_right.1 hd_P).1
        (subset_biUnion_of_mem (T.c6 c c) (mem_range.2 hr) hux_r) huxD
  rw [hπn, hπ, LRTemplate.triplePart, erase_insert hDm_not]

theorem TriplePeelSpec.c6_far {T : LRTemplate} {X_ex : Finset (LRVertex T)}
    {xp : Option ℕ} {c k : ℕ} (hs : TriplePeelSpec T X_ex xp c k) {r₁ r₂ : ℕ}
    (hr₁ : r₁ ≤ 3 * k) (hr₂ : r₂ ≤ 3 * k) (hfar : r₁ + 2 ≤ r₂ ∨ r₂ + 2 ≤ r₁) :
    classDeg T.toGraph (T.c6 c c r₁) (T.c6 c c r₂) = some 0 := by
  have ha2 := hs.ha2; have hab := hs.hab; have hb := hs.hb
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hc_ge := hs.hc_ge; have hell_gt := hs.hell_gt; have hc_eq := hs.hc_eq
  have z1 := T.classDeg_pSet_c6_zero hs.ha2 hs.hab hs.hb (d := c) (c := c) (m := r₂)
    (j := c - 1 - r₁) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
    (hs.k22_zero _ _) (hs.k22_zero _ _) (hs.k22_zero _ _)
  have z2 := T.classDeg_pSet_c6_zero hs.ha2 hs.hab hs.hb (d := c) (c := c) (m := r₂)
    (j := c + r₁) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
    (hs.k22_zero _ _) (hs.k22_zero _ _) (hs.k22_zero _ _)
  have z3 := T.classDeg_pSet_c6_zero hs.ha2 hs.hab hs.hb (d := c) (c := c) (m := r₂)
    (j := T.nP - 1 - r₁) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
    (hs.k22_zero _ _) (hs.k22_zero _ _) (hs.k22_zero _ _)
  exact classDeg_union_left z1 (classDeg_union_left z2 z3)

theorem TriplePeelSpec.c6_self_bal {T : LRTemplate} {X_ex : Finset (LRVertex T)}
    {xp : Option ℕ} {c k : ℕ} (hs : TriplePeelSpec T X_ex xp c k) {r : ℕ} (hr : r ≤ 3 * k) :
    IsBalancedWrt T.toGraph (T.c6 c c r) (T.c6 c c r) := by
  have ha2 := hs.ha2; have hab := hs.hab; have hb := hs.hb
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hc_ge := hs.hc_ge; have hell_gt := hs.hell_gt; have hc_eq := hs.hc_eq
  have hbal := T.isBalancedWrt_c6_self hs.ha2 hs.hab hs.hb 0 r (Or.inl rfl)
    (by omega) (by omega) (by omega) (fun _ _ _ _ _ ↦ hs.k22_zero _ _) ?_
  · simpa [← hc_eq] using hbal
  · by_cases hr0 : r = 0
    · exact Or.inl ⟨rfl, hr0, hc_eq ▸ hs.intr_c6_zero.1, hc_eq ▸ hs.intr_c6_zero.2.1,
        hs.intr_c6_zero.2.2⟩
    · obtain ⟨i1, i2, i3⟩ := hs.intr_c6_mod r (by omega) hr
      exact Or.inr ⟨Or.inr (by omega), by simp [← hc_eq, i1, i2], by simp [← hc_eq, i2, i3]⟩

private lemma TriplePeelSpec.step_E1_E2 {T : LRTemplate} {X_ex : Finset (LRVertex T)}
    {xp : Option ℕ} {c k : ℕ} (hs : TriplePeelSpec T X_ex xp c k) {m : ℕ} (hm : m < k)
    (hst : CRStepState T.toGraph (3 * m + 2) (T.c6 c c (3 * m)) (T.tripleD X_ex c k (m + 1)))
    (hπ : colorPartition T.toGraph (3 * m + 2) =
      insert (T.c6 c c (3 * m)) (insert (T.tripleD X_ex c k (m + 1))
        (insert (T.tripleE xp c k m (3 * m)) ((range (3 * m)).image (T.c6 c c))))) :
    CRStepState T.toGraph (3 * (m + 1) + 1) (T.c6 c c (3 * m + 2))
      (T.tripleE xp c k (m + 1) (3 * (m + 1))) ∧
    colorPartition T.toGraph (3 * (m + 1) + 1) = T.triplePart X_ex xp c k (m + 1) := by
  have ha2 := hs.ha2; have hab := hs.hab; have hb := hs.hb
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hc_ge := hs.hc_ge; have hell_gt := hs.hell_gt; have hc_eq := hs.hc_eq
  obtain ⟨u0, hu0⟩ := T.pSet_nonempty (m := 0) (by omega)
  have hu0_not_c6 : ∀ r ≤ 3 * k, u0 ∉ T.c6 c c r := fun r hr hmem ↦ by
    rcases mem_union.1 hmem with h1 | h2
    · exact disjoint_left.1 (T.pSet_disjoint (i := 0) (j := c - 1 - r) (by omega)) hu0 h1
    · rcases mem_union.1 h2 with h2a | h2b
      · exact disjoint_left.1 (T.pSet_disjoint (i := 0) (j := c + r) (by omega)) hu0 h2a
      · exact disjoint_left.1 (T.pSet_disjoint (i := 0) (j := T.nP - 1 - r) (by omega)) hu0 h2b
  have hu0_not_D1 : u0 ∉ T.tripleD X_ex c k (m + 1) := fun hmem ↦ by
    rcases mem_union.1 hmem with hxX | hxJ
    · exact disjoint_left.1 (hs.X_disj_pSet 0 (by omega) hs.xp_ne_zero) hxX hu0
    · obtain ⟨j, hj, hxj⟩ := mem_biUnion.1 hxJ
      exact hu0_not_c6 (3 * j) (by rw [mem_Icc] at hj; omega) hxj
  have hD1_zero : ∀ r ≤ 3 * m + 1,
      classDeg T.toGraph (T.tripleD X_ex c k (m + 1)) (T.c6 c c r) = some 0 := by
    intro r hr
    refine classDeg_eq_some_iff.2 ⟨hs.X_nonempty.mono subset_union_left, fun x hx ↦ ?_⟩
    rcases mem_union.1 hx with hxX | hxJ
    · exact (classDeg_eq_some_iff.1 (hs.X_zero_c6 r (by omega)).1).2 x hxX
    · obtain ⟨j, hj, hxj⟩ := mem_biUnion.1 hxJ
      rw [mem_Icc] at hj
      exact (classDeg_eq_some_iff.1
        (hs.c6_far (by omega) (by omega) (by omega))).2 x hxj
  -- Sub-step 1 (`3m + 2 → 3m + 3`): pivot `c6 c c (3m)` splits `tripleE m (3m)`
  have hEm_mem : T.tripleE xp c k m (3 * m) ∈ colorPartition T.toGraph (3 * m + 2) := by
    rw [hπ]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have hdA1 : classDeg T.toGraph (T.c6 c c (3 * m + 1)) (T.c6 c c (3 * m)) = some 1 :=
    T.classDeg_c6_consec_one hs.ha2 hs.hab hs.hb (by omega) (by omega) (by omega) (by omega)
      le_rfl (by omega) (Or.inr rfl) (fun _ _ _ _ _ ↦ hs.k22_zero _ _)
  have h0_mem1 : 0 ∈ T.tripleEIdx xp c k m (3 * m + 2) :=
    mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega), hs.xp_ne_zero,
      fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩⟩
  have hdB1 : classDeg T.toGraph (T.tripleE xp c k m (3 * m + 2)) (T.c6 c c (3 * m)) = some 0 := by
    refine classDeg_biUnion_left ⟨0, h0_mem1⟩ fun j hj ↦ ?_
    simp only [LRTemplate.tripleEIdx, mem_filter, mem_range] at hj
    have hnj := hj.2.2.2 m le_rfl (by omega)
    exact T.classDeg_pSet_c6_zero hs.ha2 hs.hab hs.hb (by omega) (by omega) le_rfl (by omega)
      hj.1 (by omega) (hs.k22_zero _ _) (hs.k22_zero _ _) (hs.k22_zero _ _)
  obtain ⟨hs1, hπ1⟩ := hst.next hEm_mem (hs.tripleE_split1 hm).1 (hs.tripleE_split1 hm).2
    hdA1 hdB1 (by decide) (fun X hX hXne ↦ by
      rw [hπ, mem_insert, mem_insert, mem_insert, mem_image] at hX
      rcases hX with rfl | rfl | rfl | ⟨r, hr, rfl⟩
      · exact hs.c6_self_bal (by omega)
      · exact isBalancedWrt_of_classDeg_some (hD1_zero (3 * m) (by omega))
      · exact absurd rfl hXne
      · rw [mem_range] at hr
        by_cases hcon : r + 1 = 3 * m
        · exact isBalancedWrt_of_classDeg_some
            (T.classDeg_c6_consec_one hs.ha2 hs.hab hs.hb (by omega) (by omega) (by omega)
              (by omega) le_rfl (by omega) (Or.inl hcon) (fun _ _ _ _ _ ↦ hs.k22_zero _ _))
        · exact isBalancedWrt_of_classDeg_some (hs.c6_far (by omega) (by omega) (by omega)))
  have hu0_Em : u0 ∈ T.tripleE xp c k m (3 * m) :=
    subset_biUnion_of_mem T.pSet (mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega),
      hs.xp_ne_zero, fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩⟩) hu0
  have hEm_ne1 : T.c6 c c (3 * m) ≠ T.tripleE xp c k m (3 * m) :=
    fun e ↦ hu0_not_c6 (3 * m) (by omega) (e.symm ▸ hu0_Em)
  have hEm_ne2 : T.tripleD X_ex c k (m + 1) ≠ T.tripleE xp c k m (3 * m) :=
    fun e ↦ hu0_not_D1 (e.symm ▸ hu0_Em)
  have hEm_not : T.tripleE xp c k m (3 * m) ∉ (range (3 * m)).image (T.c6 c c) := by
    simp only [mem_image, mem_range, not_exists, not_and]
    exact fun r hr e ↦ hu0_not_c6 r (by omega) (e ▸ hu0_Em)
  rw [hπ, erase_insert_of_ne hEm_ne1, erase_insert_of_ne hEm_ne2, erase_insert hEm_not] at hπ1
  -- Sub-step 2 (`3m + 3 → 3m + 4`): pivot `c6 c c (3m + 1)` splits `tripleE m (3m + 2)`
  have hEm2_mem : T.tripleE xp c k m (3 * m + 2) ∈ colorPartition T.toGraph (3 * m + 2 + 1) := by
    rw [hπ1]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hdA2 : classDeg T.toGraph (T.c6 c c (3 * m + 2)) (T.c6 c c (3 * m + 1)) = some 1 :=
    T.classDeg_c6_consec_one hs.ha2 hs.hab hs.hb (by omega) (by omega) (by omega) (by omega)
      le_rfl (by omega) (Or.inr rfl) (fun _ _ _ _ _ ↦ hs.k22_zero _ _)
  have h0_mem2 : 0 ∈ T.tripleEIdx xp c k (m + 1) (3 * (m + 1)) :=
    mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega), hs.xp_ne_zero,
      fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩⟩
  have hdB2 : classDeg T.toGraph (T.tripleE xp c k (m + 1) (3 * (m + 1)))
      (T.c6 c c (3 * m + 1)) = some 0 := by
    refine classDeg_biUnion_left ⟨0, h0_mem2⟩ fun j hj ↦ ?_
    simp only [LRTemplate.tripleEIdx, mem_filter, mem_range] at hj
    exact T.classDeg_pSet_c6_zero hs.ha2 hs.hab hs.hb (by omega) (by omega) le_rfl (by omega)
      hj.1 (by omega) (hs.k22_zero _ _) (hs.k22_zero _ _) (hs.k22_zero _ _)
  obtain ⟨hs2, hπ2⟩ := hs1.next hEm2_mem (hs.tripleE_split2 hm).1 (hs.tripleE_split2 hm).2
    hdA2 hdB2 (by decide) (fun X hX hXne ↦ by
      rw [hπ1, mem_insert, mem_insert, mem_insert, mem_insert, mem_image] at hX
      rcases hX with rfl | rfl | rfl | rfl | ⟨r, hr, rfl⟩
      · exact hs.c6_self_bal (by omega)
      · exact absurd rfl hXne
      · exact isBalancedWrt_of_classDeg_some
          (T.classDeg_c6_consec_one hs.ha2 hs.hab hs.hb (by omega) (by omega) (by omega)
            (by omega) le_rfl (by omega) (Or.inl rfl) (fun _ _ _ _ _ ↦ hs.k22_zero _ _))
      · exact isBalancedWrt_of_classDeg_some (hD1_zero (3 * m + 1) le_rfl)
      · rw [mem_range] at hr
        exact isBalancedWrt_of_classDeg_some (hs.c6_far (by omega) (by omega) (by omega)))
  have hu0_Em2 : u0 ∈ T.tripleE xp c k m (3 * m + 2) :=
    subset_biUnion_of_mem T.pSet h0_mem1 hu0
  have hne2_1 : T.c6 c c (3 * m + 1) ≠ T.tripleE xp c k m (3 * m + 2) :=
    fun e ↦ hu0_not_c6 (3 * m + 1) (by omega) (e.symm ▸ hu0_Em2)
  have hnot2 : T.tripleE xp c k m (3 * m + 2) ∉
      insert (T.c6 c c (3 * m)) (insert (T.tripleD X_ex c k (m + 1))
        ((range (3 * m)).image (T.c6 c c))) := by
    simp only [mem_insert, mem_image, mem_range, not_or, not_exists, not_and]
    exact ⟨fun e ↦ hu0_not_c6 (3 * m) (by omega) (e ▸ hu0_Em2),
      fun e ↦ hu0_not_D1 (e ▸ hu0_Em2), fun r hr e ↦ hu0_not_c6 r (by omega) (e ▸ hu0_Em2)⟩
  rw [hπ1, erase_insert_of_ne hne2_1, erase_insert hnot2] at hπ2
  have hr_eq : (3 * m + 2 + 1 + 1) = 3 * (m + 1) + 1 := by omega
  refine ⟨hr_eq ▸ hs2, ?_⟩
  rw [← hr_eq, hπ2]
  ext X
  simp only [LRTemplate.triplePart, mem_insert, mem_image, mem_range]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | ⟨r, hr, rfl⟩)
    · exact Or.inr (Or.inr ⟨3 * m + 2, by omega, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨3 * m + 1, by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨3 * m, by omega, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨r, by omega, rfl⟩)
  · rintro (rfl | rfl | ⟨r, hr, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inl rfl)
    · by_cases e2 : r = 3 * m + 2
      · exact Or.inl (e2 ▸ rfl)
      · by_cases e1 : r = 3 * m + 1
        · exact Or.inr (Or.inr (Or.inl (e1 ▸ rfl)))
        · by_cases e0 : r = 3 * m
          · exact Or.inr (Or.inr (Or.inr (Or.inl (e0 ▸ rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, by omega, rfl⟩))))

/-- Full `(0 1 1)^k` peeling theorem: proves `degreeSet = {2, 3}` and advances `3k + 2` rounds to
`CRStepState T.toGraph (3 * k + 2) (T.c6 c c (3 * k)) X_ex`. -/
theorem TriplePeelSpec.peel_to_end {T : LRTemplate} {X_ex : Finset (LRVertex T)}
    {xp : Option ℕ} {c k : ℕ} (hs : TriplePeelSpec T X_ex xp c k) :
    degreeSet T.toGraph = {2, 3} ∧
    CRStepState T.toGraph (3 * k + 2) (T.c6 c c (3 * k)) X_ex ∧
    colorPartition T.toGraph (3 * k + 2) =
      insert (T.c6 c c (3 * k)) (insert X_ex
        (insert (T.tripleE xp c k k (3 * k)) ((range (3 * k)).image (T.c6 c c)))) := by
  have ha2 := hs.ha2; have hab := hs.hab; have hb := hs.hb
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hc_ge := hs.hc_ge; have hell_gt := hs.hell_gt; have hc_eq := hs.hc_eq
  obtain ⟨u2, hu2⟩ := hs.X_nonempty.mono (subset_union_left (s₂ := _))
  have hsubE0 : T.pSet 0 ⊆ T.tripleE xp c k 0 0 :=
    subset_biUnion_of_mem T.pSet (mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega),
      hs.xp_ne_zero, fun _ _ _ ↦ ⟨by omega, by omega, by omega⟩⟩)
  obtain ⟨u3, hu3⟩ := (T.pSet_nonempty (m := 0) (by omega)).mono hsubE0
  have hdeg : degreeSet T.toGraph = {2, 3} := by
    ext d; simp only [mem_degreeSet, mem_insert, mem_singleton]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, ?_⟩
    · rcases mem_union.1 (hs.univ_eq0 ▸ mem_univ x) with h2 | h3
      · exact Or.inl (hx.symm.trans (hs.deg_D0 x h2))
      · exact Or.inr (hx.symm.trans (hs.deg_E0 x h3))
    · rintro (rfl | rfl)
      · exact ⟨u2, hs.deg_D0 u2 hu2⟩
      · exact ⟨u3, hs.deg_E0 u3 hu3⟩
  have hU2 : univ.filter (fun v ↦ T.toGraph.degree v = 2) = T.tripleD X_ex c k 0 := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hs.deg_D0 x hx⟩
    rcases mem_union.1 (hs.univ_eq0 ▸ mem_univ x) with h2 | h3
    · exact h2
    · have := hs.deg_E0 x h3; omega
  have hU3 : univ.filter (fun v ↦ T.toGraph.degree v = 3) = T.tripleE xp c k 0 0 := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hs.deg_E0 x hx⟩
    rcases mem_union.1 (hs.univ_eq0 ▸ mem_univ x) with h2 | h3
    · have := hs.deg_D0 x h2; omega
    · exact h3
  obtain ⟨hs1, hπ1⟩ := CRStepState.of_degreeSet hdeg (by decide)
  rw [hU2, hU3] at hs1 hπ1
  have hπ1' : colorPartition T.toGraph 1 = T.triplePart X_ex xp c k 0 := by
    rw [hπ1]; simp [LRTemplate.triplePart]
  have hind : ∀ m ≤ k, ∃ Prev,
      CRStepState T.toGraph (3 * m + 1) Prev (T.tripleE xp c k m (3 * m)) ∧
      colorPartition T.toGraph (3 * m + 1) = T.triplePart X_ex xp c k m := by
    intro m; induction m with
    | zero => intro _; exact ⟨_, hs1, hπ1'⟩
    | succ m' ih =>
      intro hm
      obtain ⟨Prev, hsm, hπm⟩ := ih (by omega)
      obtain ⟨hsD, hπD⟩ := hs.step_D (by omega) hsm hπm
      obtain ⟨hsE, hπE⟩ := hs.step_E1_E2 (by omega) hsD hπD
      exact ⟨_, hsE, hπE⟩
  obtain ⟨Prev, hsk, hπk⟩ := hind k le_rfl
  obtain ⟨hs_end, hπ_end⟩ := hs.step_D le_rfl hsk hπk
  have hDk1 : T.tripleD X_ex c k (k + 1) = X_ex := by
    simp [LRTemplate.tripleD]
  rw [hDk1] at hs_end hπ_end
  exact ⟨hdeg, hs_end, hπ_end⟩

/-! ### Pair-index neighbor helper and concrete specs for `evenLR23_5`, `evenLR23_6`, `oddLR23_5` -/

theorem degInto_biUnion_pSet_of_k22_zero (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (_hb : T.b < T.nP) (hk22 : ∀ i j, T.k22 i j = false) {DIdx : Finset ℕ}
    (hD_lt : ∀ j ∈ DIdx, j < T.nP) (h0 : 0 ∉ DIdx) (haD : T.a ∉ DIdx) (hbD : T.b ∉ DIdx)
    {i : ℕ} (hi : i < T.nP) (hiD : i ∉ DIdx) {x : LRVertex T} (hx : x ∈ T.pSet i) :
    degInto T.toGraph (DIdx.biUnion T.pSet) x =
      (if 0 < i ∧ i - 1 ∈ DIdx then 1 else 0) + (if i + 1 ∈ DIdx then 1 else 0) := by
  have hpw : (DIdx : Set ℕ).PairwiseDisjoint T.pSet := fun _ _ _ _ hne ↦ T.pSet_disjoint hne
  rw [degInto_biUnion _ _ hpw]
  have hterm : ∀ j ∈ DIdx, degInto T.toGraph (T.pSet j) x =
      (if 0 < i ∧ i - 1 = j then 1 else 0) + (if i + 1 = j then 1 else 0) := by
    intro j hj
    have hj_lt := hD_lt j hj
    have hji : i ≠ j := fun e ↦ hiD (e ▸ hj)
    by_cases h1 : j + 1 = i
    · have : 0 < i ∧ i - 1 = j := ⟨by omega, by omega⟩
      have : i + 1 ≠ j := by omega
      simp only [‹0 < i ∧ i - 1 = j›, and_self, ↓reduceIte, ‹i + 1 ≠ j›, Nat.add_zero]
      exact (classDeg_eq_some_iff.1
        (T.classDeg_pSet_consec ha hab hi hj_lt (Or.inr h1))).2 x hx
    · by_cases h2 : i + 1 = j
      · have : ¬ (0 < i ∧ i - 1 = j) := by omega
        simp only [this, ↓reduceIte, h2, Nat.zero_add]
        exact (classDeg_eq_some_iff.1
          (T.classDeg_pSet_consec ha hab hi hj_lt (Or.inl h2))).2 x hx
      · have hn1 : ¬ (0 < i ∧ i - 1 = j) := by omega
        simp only [hn1, ↓reduceIte, h2, Nat.add_zero]
        have g := T.classDeg_pSet_k22 ha hab (i := i) (j := j) hi hj_lt (by omega)
          (fun ⟨_, hab'⟩ ↦ hab'.elim (fun e ↦ haD (e ▸ hj)) (fun e ↦ hbD (e ▸ hj)))
          (fun ⟨e0, _⟩ ↦ h0 (e0 ▸ hj))
        rw [hk22, Bool.toNat_false, mul_zero] at g
        exact (classDeg_eq_some_iff.1 g).2 x hx
  rw [sum_congr rfl hterm, sum_add_distrib]
  congr 1
  · by_cases hi0 : 0 < i
    · simp [hi0]
    · simp [hi0]
  · simp


end Papers.arxiv_2510_20802
