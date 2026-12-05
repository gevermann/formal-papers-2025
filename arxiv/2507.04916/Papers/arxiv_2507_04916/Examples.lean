module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazumasa Shinagawa, Koji Nuida, "Cyclic
   Equalizability of Words and Its Application to Card-Based Cryptography", arXiv:2507.04916
   (v1), https://arxiv.org/abs/2507.04916v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04916.CardCryptography

import Mathlib.Tactic.FinCases

/-!
# Concrete Protocols, Counterexamples, and Appendix Examples

This module formalizes the concrete cryptographic protocols, counterexamples, and Appendix A
constructions from Kazumasa Shinagawa and Koji Nuida,
*Cyclic Equalizability of Words and Its Application to Card-Based Cryptography*
(`arXiv:2507.04916v1`):

- Section 1.2 & 5.2: den Boer's five-card trick for 2-bit AND (`fiveCardTrick`), the 4-card
  protocol for 2-bit equality (`fourCardEq2`), and the Heather--Schneider--Teague /
  Shinagawa--Mizuki 6-card trick for 3-bit equality (`sixCardEq3`) achieving the
  $\max(N_0, N_1)$ lower bound with equality (`sixCardEq3_tight_lower_bound`).
- Section 6: proof that the three words `1001`, `1010`, `1100` are not `0`-cyclically
  equalizable (`not_zero_cyclicallyEqualizable_1001_1010_1100`).
- Appendix A: explicit verification of the 20-bit binary pair (`appA_w1`, `appA_w2`), its
  deletion reductions (`appA_w1'`, `appA_w2'`, `appA_w1''`, `appA_w2''`), intermediate
  19-bit cyclically equal words (`appA_u1`, `appA_u2`), and both the length-114 and length-76
  simultaneous insertion witnesses (`appA_u'''1`, `appA_u'''2`, `appA_v'''1`, `appA_v'''2`).

## Source correspondence

- Section 1.2 & 5.2: `fiveCardTrick`, `fiveCardTrick_numCards`,
  `fiveCardTrick_three_words_cyclicallyEqualizable`, `fiveCardTrick_step3_cyclicallyEqualFamily`,
  `fiveCardTrick_singleColDeltaInsert`, `fiveCardTrick_isInformationErasure`, `fourCardEq2`,
  `sixCardEq3`, `sixCardEq3_tight_lower_bound`.
- Section 6 (third bullet): `not_zero_cyclicallyEqualizable_1001_1010_1100`.
- Appendix A (Steps 1–10 and concluding remark): `appA_w1`, `appA_w2`, `appA_u1`, `appA_u2`,
  `appA_reduction_and_step7`, `appA_equalizeSlots_eq_step7`, `appA_u'''_witness`,
  `appA_v'''_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_04916

open List

/-! ### Sections 1.2 and 5.2: Concrete single-cut full-open protocols -/

section ConcreteProtocols

/-- Two-bit Boolean AND function `x₀ ∧ x₁`. -/
def and2 (x : Fin 2 → Bool) : Bool := x 0 && x 1

/-- den Boer's five-card trick computing 2-bit AND as a single-cut full-open protocol. -/
def fiveCardTrick : SingleCutFullOpenProtocol and2 where
  perm := Equiv.swap 0 1
  insertions := ![ [], [true], [], [] ]
  targetZero := [true, false, true, false, true]
  targetOne := [false, true, true, true, false]
  not_isRotated_targets := by decide
  output_spec := fun x ↦ by
    have hx : x = ![x 0, x 1] := by
      ext i; fin_cases i <;> rfl
    rw [hx]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> decide

/-- The five-card trick uses exactly `5` cards. -/
theorem fiveCardTrick_numCards : fiveCardTrick.numCards = 5 := by decide

/-- Exact card sequences `s(a, b)` produced by the five-card trick before the random cut. -/
theorem fiveCardTrick_word_cases :
    fiveCardTrick.protocolWord ![false, false] = [true, false, true, false, true] ∧
    fiveCardTrick.protocolWord ![false, true] = [true, false, true, true, false] ∧
    fiveCardTrick.protocolWord ![true, false] = [false, true, true, false, true] ∧
    fiveCardTrick.protocolWord ![true, true] = [false, true, true, true, false] := by
  decide

/-- The three words `1001`, `1010`, `0101` arising in the five-card trick are `{1}`-cyclically
equalizable by inserting `1` in the middle. -/
theorem fiveCardTrick_three_words_cyclicallyEqualizable :
    CyclicallyEqualizable ({true} : Set Bool)
      ![[true, false, false, true], [true, false, true, false], [false, true, false, true]] := by
  rw [cyclicallyEqualizable_iff]
  refine ⟨![[true, false, true, false, true], [true, false, true, true, false],
      [false, true, true, false, true]],
    simDeltaInsert_iff.mpr
      ⟨4, ![ ![true, false, false, true], ![true, false, true, false],
          ![false, true, false, true] ],
        ![ [], [], [true], [], [] ], ?_, ?_, ?_⟩,
    List.isCyclicallyEqual_iff.mpr ?_⟩
  · intro j c hc
    fin_cases j <;> simp_all
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide

/-- The three length-`5` words `10101`, `10110`, `01101` arising after Step 3 of the five-card
trick form a cyclically equal family (and pairwise cyclically equal words). -/
theorem fiveCardTrick_step3_cyclicallyEqualFamily :
    CyclicallyEqualFamily
      ![ ![true, false, true, false, true],
         ![true, false, true, true, false],
         ![false, true, true, false, true] ] := by
  intro i j
  rw [cyclicallyEqualPair_iff_isRotated]
  fin_cases i <;> fin_cases j <;> decide

/-- Inserting `true` at gap `2` is a single-column `{1}`-insertion transforming the three
length-`4` words `1001`, `1010`, `0101` into the three length-`5` words `10101`, `10110`,
`01101`. -/
theorem fiveCardTrick_singleColDeltaInsert :
    SingleColDeltaInsert ({true} : Set Bool)
      ![[true, false, false, true], [true, false, true, false], [false, true, false, true]]
      ![[true, false, true, false, true], [true, false, true, true, false],
        [false, true, true, false, true]] := by
  refine singleColDeltaInsert_iff.mpr
    ⟨4, ![ ![true, false, false, true], ![true, false, true, false],
        ![false, true, false, true] ],
      2, true, Set.mem_singleton true, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide

/-- The insertion scheme `![[], [true], [], []]` achieves information erasure for the three
`4`-card commitment sequences `1001`, `1010`, `0101` arising when `a ∧ b = 0` in the five-card
trick. -/
theorem fiveCardTrick_isInformationErasure :
    IsInformationErasure (n := 4) (by decide)
      ({![true, false, false, true], ![true, false, true, false],
        ![false, true, false, true]} : Set (Fin 4 → Bool))
      ![[], [true], [], []] := by
  rw [isInformationErasure_iff]
  intro x hx y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide

/-- Two-bit equality function `x₀ == x₁`. -/
def eq2 (x : Fin 2 → Bool) : Bool := x 0 == x 1

/-- The four-card single-cut full-open protocol for 2-bit equality. -/
def fourCardEq2 : SingleCutFullOpenProtocol eq2 where
  perm := Equiv.swap 2 3
  insertions := fun _ ↦ []
  targetZero := [false, true, false, true]
  targetOne := [false, true, true, false]
  not_isRotated_targets := by decide
  output_spec := fun x ↦ by
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> decide

/-- The 2-bit equality protocol uses `4` cards. -/
theorem fourCardEq2_numCards : fourCardEq2.numCards = 4 := by decide

/-- Three-bit equality function `x₀ == x₁ ∧ x₁ == x₂`. -/
def eq3 (x : Fin 3 → Bool) : Bool := (x 0 == x 1) && (x 1 == x 2)

/-- The six-card trick for 3-bit equality (Heather--Schneider--Teague / Shinagawa--Mizuki). -/
def sixCardEq3 : SingleCutFullOpenProtocol eq3 where
  perm := Equiv.swap 1 3 * Equiv.swap 2 4
  insertions := fun _ ↦ []
  targetZero := [false, false, false, true, true, true]
  targetOne := [false, true, false, true, false, true]
  not_isRotated_targets := by decide
  output_spec := fun x ↦ by
    have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
    rw [hx]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> decide

/-- The six-card trick uses `6` cards and attains the `max(N₀, N₁)` lower bound with equality. -/
theorem sixCardEq3_tight_lower_bound :
    sixCardEq3.numCards = 6 ∧
      numInputsWithOutput eq3 false = 6 ∧
      numInputsWithOutput eq3 true = 2 ∧
      max (numInputsWithOutput eq3 false) (numInputsWithOutput eq3 true) = sixCardEq3.numCards := by
  have hc : sixCardEq3.numCards = 6 := by decide
  have h0 : numInputsWithOutput eq3 false = 6 := by decide
  have h1 : numInputsWithOutput eq3 true = 2 := by decide
  refine ⟨hc, h0, h1, by omega⟩

end ConcreteProtocols

/-! ### Section 6: Counterexample to `0`-cyclic equalizability for three binary words -/

section ZeroCyclicCounterexample

private lemma replicate_true_cons_eq_iff :
    ∀ (a b c d : ℕ),
      true :: replicate a false ++ true :: replicate b false =
        true :: replicate c false ++ true :: replicate d false →
      a = c ∧ b = d
  | 0, b, 0, d, h => by
    have hlen := congrArg List.length h
    simp only [length_append, length_cons, length_replicate] at hlen
    exact ⟨rfl, by omega⟩
  | 0, b, c + 1, d, h => by
    simp [replicate_succ] at h
  | a + 1, b, 0, d, h => by
    simp [replicate_succ] at h
  | a + 1, b, c + 1, d, h => by
    simp only [replicate_succ, cons_append, cons.injEq, true_and] at h
    have ih := replicate_true_cons_eq_iff a b c d (by simpa using h)
    exact ⟨congrArg Nat.succ ih.1, ih.2⟩

private lemma getElem_two_true_eq_true {a b j : ℕ}
    (hj : j < (true :: replicate a false ++ true :: replicate b false).length)
    (ht : (true :: replicate a false ++ true :: replicate b false)[j] = true) :
    j = 0 ∨ j = a + 1 := by
  cases j with
  | zero => exact Or.inl rfl
  | succ k =>
    simp only [cons_append, getElem_cons_succ] at ht
    by_cases hk : k < a
    · rw [getElem_append_left (by simp [hk])] at ht
      simp at ht
    · by_cases hkeq : k = a
      · exact Or.inr (by omega)
      · have hge : (replicate a false).length ≤ k := by simp; omega
        rw [getElem_append_right hge, getElem_cons] at ht
        split_ifs at ht with h0
        · simp at h0; omega
        · simp at ht

private lemma isRotated_two_true {a b c d : ℕ}
    (hrot : true :: replicate a false ++ true :: replicate b false ~r
      true :: replicate c false ++ true :: replicate d false) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  let L₁ := true :: replicate a false ++ true :: replicate b false
  let L₂ := true :: replicate c false ++ true :: replicate d false
  obtain ⟨r, hr⟩ := hrot
  have hlen1 : 0 < L₁.length := by simp [L₁]
  have hlen2 : 0 < L₂.length := by simp [L₂]
  let r' := r % L₁.length
  have hr'_lt : r' < L₁.length := Nat.mod_lt r hlen1
  have hr_eq : L₁.rotate r' = L₂ := by
    rwa [← rotate_mod L₁ r] at hr
  have hget0 : L₁[r'] = true := by
    have hrot0 := congrArg (fun l : List Bool ↦ l[0]?) hr_eq
    rw [getElem?_eq_getElem (by rw [length_rotate]; exact hlen1),
      getElem?_eq_getElem hlen2, getElem_rotate] at hrot0
    have hL20 : L₂[0]'hlen2 = true := rfl
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hr'_lt, hL20, Option.some.injEq] at hrot0
    exact hrot0
  rcases getElem_two_true_eq_true hr'_lt hget0 with hr0 | hra
  · rw [hr0, rotate_zero] at hr_eq
    exact Or.inl (replicate_true_cons_eq_iff a b c d hr_eq)
  · have hsplit : L₁ =
        (true :: replicate a false) ++ (true :: replicate b false) := by
      simp [L₁]
    have hlen_pre : (true :: replicate a false).length = r' := by
      simp [hra]
    have hrot_a : L₁.rotate r' = true :: replicate b false ++ true :: replicate a false := by
      rw [hsplit, ← hlen_pre, rotate_append_length_eq]
    rw [hrot_a] at hr_eq
    have hpair := replicate_true_cons_eq_iff b a c d hr_eq
    exact Or.inr ⟨hpair.2, hpair.1⟩

private lemma eq_replicate_false_of_mem {u : List Bool} (hu : ∀ c ∈ u, c ∈ ({false} : Set Bool)) :
    u = replicate u.length false :=
  eq_replicate_iff.mpr ⟨rfl, fun c hc ↦ by simpa using hu c hc⟩

/-- The three words `1001`, `1010`, and `1100` of Hamming weight `2` are not `{0}`-cyclically
equalizable. -/
theorem not_zero_cyclicallyEqualizable_1001_1010_1100 :
    ¬ CyclicallyEqualizable ({false} : Set Bool)
      ![[true, false, false, true], [true, false, true, false], [true, true, false, false]] := by
  intro h
  rw [cyclicallyEqualizable_iff] at h
  rcases h with ⟨w', hsim, hcyc⟩
  rw [simDeltaInsert_iff] at hsim
  rcases hsim with ⟨n, v, u, hu, hw, hw'⟩
  rw [List.isCyclicallyEqual_iff] at hcyc
  have hn : n = 4 := by
    have h := congrArg List.length (hw 0)
    simp at h
    exact h.symm
  subst hn
  have hv0 : v 0 = ![true, false, false, true] := List.ofFn_injective (hw 0).symm
  have hv1 : v 1 = ![true, false, true, false] := List.ofFn_injective (hw 1).symm
  have hv2 : v 2 = ![true, true, false, false] := List.ofFn_injective (hw 2).symm
  have hu_rep : ∀ j : Fin 5, u j = replicate (u j).length false := fun j ↦
    eq_replicate_false_of_mem (hu j)
  set x0 := (u 0).length
  set x1 := (u 1).length
  set x2 := (u 2).length
  set x3 := (u 3).length
  set x4 := (u 4).length
  have hw0_rot : w' 0 ~r
      true :: replicate (2 + x1 + x2 + x3) false ++ true :: replicate (x4 + x0) false := by
    rw [hw' 0, hv0]
    have hexp : insertAtGaps u ![true, false, false, true] =
        u 0 ++ (true :: u 1 ++ false :: u 2 ++ false :: u 3 ++ true :: u 4) := by
      rw [insertAtGaps_def]
      simp [Fin.isValue, append_assoc]
    rw [hexp, hu_rep 0, hu_rep 1, hu_rep 2, hu_rep 3, hu_rep 4]
    refine IsRotated.trans ⟨x0, rfl⟩ ?_
    rw [show x0 = (replicate x0 false).length from (length_replicate ..).symm,
      rotate_append_length_eq]
    have hA : replicate x1 false ++ false :: replicate x2 false ++ false :: replicate x3 false =
        replicate (2 + x1 + x2 + x3) false := by
      rw [show 2 + x1 + x2 + x3 = x1 + (1 + (x2 + (1 + x3))) by omega]
      simp only [replicate_add, replicate_one, cons_append, nil_append, append_assoc]
    have hB : replicate x4 false ++ replicate x0 false = replicate (x4 + x0) false :=
      (replicate_add ..).symm
    rw [length_replicate]
    have hEq : true :: replicate x1 false ++ false :: replicate x2 false ++
        false :: replicate x3 false ++ true :: replicate x4 false ++ replicate x0 false =
        true :: replicate (2 + x1 + x2 + x3) false ++ true :: replicate (x4 + x0) false := by
      rw [← hA, ← hB]
      simp only [cons_append, append_assoc]
    rw [hEq]
  have hw1_rot : w' 1 ~r
      true :: replicate (1 + x1 + x2) false ++ true :: replicate (1 + x3 + x4 + x0) false := by
    rw [hw' 1, hv1]
    have hexp : insertAtGaps u ![true, false, true, false] =
        u 0 ++ (true :: u 1 ++ false :: u 2 ++ true :: u 3 ++ false :: u 4) := by
      rw [insertAtGaps_def]
      simp [Fin.isValue, append_assoc]
    rw [hexp, hu_rep 0, hu_rep 1, hu_rep 2, hu_rep 3, hu_rep 4]
    refine IsRotated.trans ⟨x0, rfl⟩ ?_
    rw [show x0 = (replicate x0 false).length from (length_replicate ..).symm,
      rotate_append_length_eq]
    have hA : replicate x1 false ++ false :: replicate x2 false =
        replicate (1 + x1 + x2) false := by
      rw [show 1 + x1 + x2 = x1 + (1 + x2) by omega]
      simp only [replicate_add, replicate_one, cons_append, nil_append]
    have hB : replicate x3 false ++ false :: (replicate x4 false ++ replicate x0 false) =
        replicate (1 + x3 + x4 + x0) false := by
      rw [show 1 + x3 + x4 + x0 = x3 + (1 + (x4 + x0)) by omega]
      simp only [replicate_add, replicate_one, cons_append, nil_append]
    rw [length_replicate]
    have hEq : true :: replicate x1 false ++ false :: replicate x2 false ++
        true :: replicate x3 false ++ false :: replicate x4 false ++ replicate x0 false =
        true :: replicate (1 + x1 + x2) false ++ true :: replicate (1 + x3 + x4 + x0) false := by
      rw [← hA, ← hB]
      simp only [cons_append, append_assoc]
    rw [hEq]
  have hw2_rot : w' 2 ~r
      true :: replicate x1 false ++ true :: replicate (2 + x2 + x3 + x4 + x0) false := by
    rw [hw' 2, hv2]
    have hexp : insertAtGaps u ![true, true, false, false] =
        u 0 ++ (true :: u 1 ++ true :: u 2 ++ false :: u 3 ++ false :: u 4) := by
      rw [insertAtGaps_def]
      simp [Fin.isValue, append_assoc]
    rw [hexp, hu_rep 0, hu_rep 1, hu_rep 2, hu_rep 3, hu_rep 4]
    refine IsRotated.trans ⟨x0, rfl⟩ ?_
    rw [show x0 = (replicate x0 false).length from (length_replicate ..).symm,
      rotate_append_length_eq]
    have hB : replicate x2 false ++ false :: (replicate x3 false ++ false ::
        (replicate x4 false ++ replicate x0 false)) =
        replicate (2 + x2 + x3 + x4 + x0) false := by
      rw [show 2 + x2 + x3 + x4 + x0 = x2 + (1 + (x3 + (1 + (x4 + x0)))) by omega]
      simp only [replicate_add, replicate_one, cons_append, nil_append]
    rw [length_replicate]
    have hEq : true :: replicate x1 false ++ true :: replicate x2 false ++
        false :: replicate x3 false ++ false :: replicate x4 false ++ replicate x0 false =
        true :: replicate x1 false ++ true :: replicate (2 + x2 + x3 + x4 + x0) false := by
      rw [← hB]
      simp only [cons_append, append_assoc]
    rw [hEq]
  have h20 := isRotated_two_true ((hw2_rot.symm.trans (hcyc 2 0)).trans hw0_rot)
  have h21 := isRotated_two_true ((hw2_rot.symm.trans (hcyc 2 1)).trans hw1_rot)
  omega

end ZeroCyclicCounterexample

/-! ### Appendix A: Concrete 20-bit binary example (length 114 and length 76) -/

section AppendixA

/-- First 20-bit word `w₁` in Appendix A (`10101 00101 01101 01000`). -/
def appA_w1 : List Bool :=
  [true, false, true, false, true, false, false, true, false, true,
   false, true, true, false, true, false, true, false, false, false]

/-- Second 20-bit word `w₂` in Appendix A (`00011 11001 00010 00111`). -/
def appA_w2 : List Bool :=
  [false, false, false, true, true, true, true, false, false, true,
   false, false, false, true, false, false, false, true, true, true]

/-- Length-18 word `w'₁` obtained after deleting `(1, 1)` columns. -/
def appA_w1' : List Bool :=
  [true, false, true, false, false, false, true, false,
   false, true, true, false, true, false, true, false, false, false]

/-- Length-18 word `w'₂` obtained after deleting `(1, 1)` columns. -/
def appA_w2' : List Bool :=
  [false, false, false, true, true, true, false, false, false, false,
   false, true, false, false, false, true, true, true]

/-- Length-14 word `w''₁` obtained after further deleting `(0, 0)` columns. -/
def appA_w1'' : List Bool :=
  [true, true, false, false, false, true, true, true, false, true, true, false, false, false]

/-- Length-14 word `w''₂` obtained after further deleting `(0, 0)` columns. -/
def appA_w2'' : List Bool :=
  [false, false, true, true, true, false, false, false, true, false, false, true, true, true]

/-- Length-19 word `u₁` obtained by cyclic equalization of `w''₁, w''₂`. -/
def appA_u1 : List Bool :=
  [true, true, true, false, false, false, false, true, true, true,
   false, false, true, true, true, true, false, false, false]

/-- Length-19 word `u₂` obtained by cyclic equalization of `w''₁, w''₂`. -/
def appA_u2 : List Bool :=
  [true, false, false, false, true, true, true, false, false, false,
   false, true, true, true, false, false, true, true, true]

/-- Encoding `0 ↦ 010101`, `1 ↦ 110101` producing length-114 words from length-19 words. -/
def appA_enc6 (b : Bool) : List Bool :=
  if b then [true, true, false, true, false, true]
  else [false, true, false, true, false, true]

/-- Length-114 cyclically equal output word `u'''₁` in Appendix A. -/
def appA_u'''1 : List Bool := appA_u1.flatMap appA_enc6

/-- Length-114 cyclically equal output word `u'''₂` in Appendix A. -/
def appA_u'''2 : List Bool := appA_u2.flatMap appA_enc6

/-- Encoding `0 ↦ 0010`, `1 ↦ 1010` producing length-76 words when `0`-deletion precedes
`1`-deletion. -/
def appA_enc4 (b : Bool) : List Bool :=
  if b then [true, false, true, false] else [false, false, true, false]

/-- Length-76 cyclically equal output word obtained via `0`-deletion first, then `1`-deletion. -/
def appA_v'''1 : List Bool := appA_u1.flatMap appA_enc4

/-- Companion length-76 cyclically equal output word. -/
def appA_v'''2 : List Bool := appA_u2.flatMap appA_enc4

private lemma simInsert_true_step2 :
    SimDeltaInsert ({true} : Set Bool) ![appA_w1', appA_w2'] ![appA_w1, appA_w2] := by
  refine simDeltaInsert_iff.mpr ⟨18, ![fun j ↦ appA_w1'[j.1], fun j ↦ appA_w2'[j.1]],
    ![[], [], [], [], [true], [], [], [], [true], [], [], [], [], [], [], [], [], [], []],
    ?_, ?_, ?_⟩
  · intro j c hc; fin_cases j <;> simp_all
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide

private lemma simInsert_false_step3 :
    SimDeltaInsert ({false} : Set Bool) ![appA_w1'', appA_w2'']
      ![appA_w1', appA_w2'] := by
  refine simDeltaInsert_iff.mpr ⟨14, ![fun j ↦ appA_w1''[j.1], fun j ↦ appA_w2''[j.1]],
    ![[], [false], [], [], [], [], [false, false], [], [], [], [false], [], [], [], []],
    ?_, ?_, ?_⟩
  · intro j c hc; fin_cases j <;> simp_all
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide

/-- Verification of Steps 1–7 of Appendix A: `appA_w1` and `appA_w2` reduce by `1`-deletion and
`0`-deletion to `appA_w1''`, `appA_w2''`, which equalize via `{0, 1}`-insertion to the
cyclically equal length-19 pair `appA_u1`, `appA_u2`. -/
theorem appA_reduction_and_step7 :
    appA_w1.length = 20 ∧ appA_w2.length = 20 ∧
    hammingWeight appA_w1 = 9 ∧ hammingWeight appA_w2 = 9 ∧
    SimDeltaInsert ({true} : Set Bool) ![appA_w1', appA_w2'] ![appA_w1, appA_w2] ∧
    SimDeltaInsert ({false} : Set Bool) ![appA_w1'', appA_w2'']
      ![appA_w1', appA_w2'] ∧
    SimDeltaInsert (Set.univ : Set Bool) ![appA_w1'', appA_w2''] ![appA_u1, appA_u2] ∧
    appA_u1.length = 19 ∧ appA_u1 ~r appA_u2 := by
  refine ⟨by decide, by decide, by decide, by decide, simInsert_true_step2, simInsert_false_step3,
    ?_, by decide, by decide⟩
  refine simDeltaInsert_iff.mpr ⟨14, ![fun j ↦ appA_w1''[j.1], fun j ↦ appA_w2''[j.1]],
    ![[true], [], [false], [], [], [], [], [], [false], [true, true], [], [], [], [], []],
    fun _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide

/-- Applying the Section 4 constructive algorithm `equalizeSlots` to the reduced 14-bit
Appendix A run lengths `μ = ![2, 3, 3, 1, 2, 3]` yields the exact Step 7 insertion counts
`ν = ![1, 1, 0, 1, 2, 0]` and exact length-19 cyclically equal words `appA_u1`, `appA_u2`. -/
theorem appA_equalizeSlots_eq_step7 :
    let μ : Fin (2 * 3) → ℕ := ![2, 3, 3, 1, 2, 3]
    let ν := equalizeSlots (N := 3) (by decide) μ
    admissibleWord1 (fun _ ↦ 0) μ = appA_w1'' ∧
      admissibleWord2 (fun _ ↦ 0) μ = appA_w2'' ∧
      ν = ![1, 1, 0, 1, 2, 0] ∧
      admissibleWord1 ν μ = appA_u1 ∧
      admissibleWord2 ν μ = appA_u2 := by
  dsimp only
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  ext i
  fin_cases i <;> decide

private def appA_u'1 : List Bool :=
  appA_w1'.flatMap (fun b ↦ if b then [true, true] else [false, true])

private def appA_u'2 : List Bool :=
  appA_w2'.flatMap (fun b ↦ if b then [true, true] else [false, true])

private def appA_u''1 : List Bool := appA_w1''.flatMap appA_enc6
private def appA_u''2 : List Bool := appA_w2''.flatMap appA_enc6

/-- Verification of Steps 8–10 of Appendix A: explicit simultaneous `{0, 1}`-insertion from the
20-bit words `(appA_w1, appA_w2)` to the cyclically equal length-114 words
`(appA_u'''1, appA_u'''2)`. -/
theorem appA_u'''_witness :
    SimDeltaInsert (Set.univ : Set Bool) ![appA_w1, appA_w2] ![appA_u'''1, appA_u'''2] ∧
      appA_u'''1.length = 114 ∧ appA_u'''2.length = 114 ∧ appA_u'''1 ~r appA_u'''2 := by
  have hu12 : appA_u1 ~r appA_u2 := by decide
  have hrot : appA_u'''1 ~r appA_u'''2 := hu12.flatMap appA_enc6
  have h1_true : SimDeltaInsert ({true} : Set Bool) ![appA_w1, appA_w2] ![appA_u'1, appA_u'2] := by
    refine simDeltaInsert_iff.mpr ⟨20, ![fun j ↦ appA_w1[j.1], fun j ↦ appA_w2[j.1]],
      ![[], [true], [true], [true], [], [], [true], [true], [true], [], [], [true],
        [true], [true], [true], [true], [true], [true], [true], [true], [true]],
      ?_, ?_, ?_⟩
    · intro j c hc; fin_cases j <;> simp_all
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide
  have h1 : SimDeltaInsert (Set.univ : Set Bool) ![appA_w1, appA_w2] ![appA_u'1, appA_u'2] :=
    h1_true.mono (Set.subset_univ _)
  have h2 : SimDeltaInsert (Set.univ : Set Bool) ![appA_u'1, appA_u'2]
      ![appA_u''1, appA_u''2] := by
    let p : List Bool := [false, true]
    refine simDeltaInsert_iff.mpr ⟨36, ![fun j ↦ appA_u'1[j.1], fun j ↦ appA_u'2[j.1]],
      ![[], [], [], [], p, [], p ++ p, [], p ++ p, [], p ++ p, [], p ++ p, [], [], [], [], [],
        [], [], p ++ p, [], p ++ p, [], p ++ p, [], [], [], p, [], p ++ p, [], p ++ p, [],
        p ++ p, [], p ++ p],
      fun _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide
  have h3 : SimDeltaInsert (Set.univ : Set Bool) ![appA_u''1, appA_u''2]
      ![appA_u'''1, appA_u'''2] := by
    let g1 := appA_enc6 true
    let g0 := appA_enc6 false
    refine simDeltaInsert_iff.mpr ⟨84, ![fun j ↦ appA_u''1[j.1], fun j ↦ appA_u''2[j.1]],
      fun j ↦
        if j.1 = 0 then g1
        else if j.1 = 12 then g0
        else if j.1 = 48 then g0
        else if j.1 = 54 then g1 ++ g1
        else [],
      fun _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide
  exact ⟨h1.trans (h2.trans h3), by decide, by decide, hrot⟩

private def appA_w0del_1 : List Bool :=
  [true, true, false, true, false, false, true, true, true, true, false, true, true, false,
   false, false]

private def appA_w0del_2 : List Bool :=
  [false, false, true, true, true, true, false, true, false, false, true, false, false, true,
   true, true]

private def appA_v'1 : List Bool :=
  appA_w0del_1.flatMap (fun b ↦ if b then [true, false] else [false, false])

private def appA_v'2 : List Bool :=
  appA_w0del_2.flatMap (fun b ↦ if b then [true, false] else [false, false])

private def appA_v''1 : List Bool := appA_w1''.flatMap appA_enc4
private def appA_v''2 : List Bool := appA_w2''.flatMap appA_enc4

/-- Verification of the concluding remark of Appendix A: deleting `0` first and then `1` produces
cyclically equal words `(appA_v'''1, appA_v'''2)` of length `19 × 4 = 76`. -/
theorem appA_v'''_witness :
    SimDeltaInsert (Set.univ : Set Bool) ![appA_w1, appA_w2] ![appA_v'''1, appA_v'''2] ∧
      appA_v'''1.length = 76 ∧ appA_v'''2.length = 76 ∧ appA_v'''1 ~r appA_v'''2 := by
  have hu12 : appA_u1 ~r appA_u2 := by decide
  have hrot : appA_v'''1 ~r appA_v'''2 := hu12.flatMap appA_enc4
  have h1 : SimDeltaInsert (Set.univ : Set Bool) ![appA_w1, appA_w2] ![appA_v'1, appA_v'2] := by
    refine simDeltaInsert_iff.mpr ⟨20, ![fun j ↦ appA_w1[j.1], fun j ↦ appA_w2[j.1]],
      ![[], [], [], [false], [false], [false], [false], [false], [], [], [], [],
        [false], [false], [false], [], [], [false], [false], [false], [false]],
      fun _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide
  have h2 : SimDeltaInsert (Set.univ : Set Bool) ![appA_v'1, appA_v'2]
      ![appA_v''1, appA_v''2] := by
    let q : List Bool := [true, false]
    refine simDeltaInsert_iff.mpr ⟨32, ![fun j ↦ appA_v'1[j.1], fun j ↦ appA_v'2[j.1]],
      ![[], [], q, [], q, [], [], [], [], [], q, [], q, [], [], [], [], [], q, [], q, [],
        q, [], q, [], q, [], q, [], q, [], q],
      fun _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide
  have h3 : SimDeltaInsert (Set.univ : Set Bool) ![appA_v''1, appA_v''2]
      ![appA_v'''1, appA_v'''2] := by
    let g1 := appA_enc4 true
    let g0 := appA_enc4 false
    refine simDeltaInsert_iff.mpr ⟨56, ![fun j ↦ appA_v''1[j.1], fun j ↦ appA_v''2[j.1]],
      fun j ↦
        if j.1 = 0 then g1
        else if j.1 = 8 then g0
        else if j.1 = 32 then g0
        else if j.1 = 36 then g1 ++ g1
        else [],
      fun _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide
  exact ⟨h1.trans (h2.trans h3), by decide, by decide, hrot⟩

end AppendixA

end Papers.arxiv_2507_04916
