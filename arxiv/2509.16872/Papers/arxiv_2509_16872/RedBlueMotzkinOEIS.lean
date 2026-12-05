module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saintan Wu, Sen-Peng Eu, Kuo-Han Ku,
   Yu-Sheng Shih, "Combinatorial proofs of Petrie Pieri rule and Plethystic Pieri rule",
   arXiv:2509.16872, https://arxiv.org/abs/2509.16872v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2509_16872.CyclePetrieMotzkin

import Mathlib.Tactic.FinCases
import Papers.arxiv_2509_16872.CyclePetrieDetour
import Papers.arxiv_2509_16872.MotzkinRayShooting

/-!
# Red--Blue Motzkin Enumeration, OEIS Conjectures, and `UHUHDHD` Witness

Formalizes §8.1.3 (`L2366--2379`) and the Remark after `lemma:MotzkinChar` (`sec:proofMotzkin`,
`L1954`) of Wu--Eu--Ku--Shih (`Rev1-Petri.tex`, `arXiv:2509.16872v2`):

* Enumeration of red--blue Motzkin paths (`redBlueMotzkinCount`, `card_redBlue_motzkinPath_eq`),
  permutations avoiding an increasing subsequence of length `4` (`permLisLeThreeCount`, OEIS
  A005802), and `2`-colored noncrossing set partitions (`twoColoredNoncrossingPartitionCount`,
  OEIS A216947), along with the conjecture predicate `RedBlueMotzkinMatchesOeisAt` and its
  verification for `n = 1, 2`.
* The explicit length-`7` red--blue Motzkin path `uhuhdhdMotzkinPath` (`UHUHDHD`) witnessing that
  `IsRedBlue` is strictly weaker than arising from a cycle Petrie matrix.

## Main declarations

- `redBlueMotzkinCount`, `card_redBlue_motzkinPath_eq`
- `HasIncreasingFour`, `permLisLeThreeCount`
- `IsPartitionArc`, `IsNoncrossingArcColoring`, `twoColoredNoncrossingPartitionCount`
- `RedBlueMotzkinMatchesOeisAt`, `redBlueMotzkinMatchesOeisAt_one`,
  `redBlueMotzkinMatchesOeisAt_two`
- `uhuhdhdMotzkinPath`, `exists_isRedBlue_not_cyclePetrieMotzkinPath`

## Source correspondence

Source: `Rev1-Petri.tex` (`arXiv:2509.16872v2`):
* §8.1.3 (Red--blue Motzkin paths & OEIS Question `L2366--2379`): `redBlueMotzkinCount`,
  `permLisLeThreeCount`, `twoColoredNoncrossingPartitionCount`, `RedBlueMotzkinMatchesOeisAt`,
  `redBlueMotzkinMatchesOeisAt_one`, `redBlueMotzkinMatchesOeisAt_two`.
* Remark (`sec:proofMotzkin`, `L1954`): `uhuhdhdMotzkinPath`,
  `exists_isRedBlue_not_cyclePetrieMotzkinPath`.
-/

public section

namespace Papers.arxiv_2509_16872

open Finset

section RedBlueMotzkinOEIS
/-! ### §8.1.3 Red--Blue Motzkin Enumeration, OEIS A005802 & A216947, and `UHUHDHD` Witness -/

open Combinatorics

private def redBluePathAux :
    {p h : ℕ} → ℕ → ℕ → ℕ → ℕ → ℕ → MotzkinPath p h 0 → Bool
  | 0, _, _, ub, ur, db, dr, .nil _ => decide (dr ≤ ub ∧ db ≤ ur)
  | _ + 1, _, lev, ub, ur, db, dr, .cons .up _ tail =>
    let ub' := if Even lev then ub + 1 else ub; let ur' := if Even lev then ur else ur + 1
    decide (dr ≤ ub' ∧ db ≤ ur') && redBluePathAux lev ub' ur' db dr tail
  | _ + 1, _, lev, ub, ur, db, dr, .cons .level _ tail =>
    redBluePathAux (lev + 1) ub ur db dr tail
  | _ + 1, _, lev, ub, ur, db, dr, .cons .down _ tail =>
    let db' := if Even lev then db + 1 else db; let dr' := if Even lev then dr else dr + 1
    decide (dr' ≤ ub ∧ db' ≤ ur) && redBluePathAux lev ub ur db' dr' tail

private def redBluePrefixProp {p h l : ℕ} (lev ub ur db dr : ℕ)
    (ω : MotzkinPath p h l) (i : ℕ) : Prop :=
  dr + #(univ.filter fun t : Fin p ↦ (t : ℕ) < i ∧ ω.step t = .down ∧
      Odd (lev + levelPrefixCount ω (t.1 + 1))) ≤
    ub + #(univ.filter fun t : Fin p ↦ (t : ℕ) < i ∧ ω.step t = .up ∧
      Even (lev + levelPrefixCount ω (t.1 + 1))) ∧
  db + #(univ.filter fun t : Fin p ↦ (t : ℕ) < i ∧ ω.step t = .down ∧
      Even (lev + levelPrefixCount ω (t.1 + 1))) ≤
    ur + #(univ.filter fun t : Fin p ↦ (t : ℕ) < i ∧ ω.step t = .up ∧
      Odd (lev + levelPrefixCount ω (t.1 + 1)))

private theorem redBluePrefixProp_zero {p h l : ℕ} (lev ub ur db dr : ℕ)
    (ω : MotzkinPath p h l) :
    redBluePrefixProp lev ub ur db dr ω 0 ↔ dr ≤ ub ∧ db ≤ ur := by
  simp [redBluePrefixProp]

private theorem levelPrefixCount_cons_succ {p h k : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? h = some k) (tail : MotzkinPath p k 0) (t : Fin p) :
    levelPrefixCount (MotzkinPath.cons s hs tail) (t.succ.1 + 1) =
      (if s = .level then 1 else 0) + levelPrefixCount tail (t.1 + 1) := by
  rw [levelPrefixCount_def, levelPrefixCount_def]
  let S₀ : Finset (Fin (p + 1)) := if s = .level then {0} else ∅
  let S₁ : Finset (Fin (p + 1)) :=
    (univ.filter fun u : Fin p ↦ (u : ℕ) < t.1 + 1 ∧ tail.step u = .level).image Fin.succ
  have hdisj : Disjoint S₀ S₁ := by
    cases s <;> simp [S₀, S₁, Finset.disjoint_left, Fin.succ_ne_zero]
  have hunion : (univ.filter fun u : Fin (p + 1) ↦
      (u : ℕ) < t.succ.1 + 1 ∧ (MotzkinPath.cons s hs tail).step u = .level) = S₀ ∪ S₁ := by
    ext u; refine Fin.cases ?_ (fun u' ↦ ?_) u
    · cases s <;> simp [S₀, S₁, MotzkinPath.step_cons_zero]
    · simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, S₁,
        Fin.val_succ, MotzkinPath.step_cons_succ]
      refine ⟨fun ⟨hu, hs'⟩ ↦ Or.inr ⟨u', ⟨Nat.lt_of_succ_lt_succ hu, hs'⟩, rfl⟩, ?_⟩
      rintro (h0 | ⟨v, ⟨hv, hs'⟩, heq⟩)
      · cases s <;> simp [S₀, Fin.succ_ne_zero] at h0
      · obtain rfl := Fin.succ_injective _ heq; exact ⟨by omega, hs'⟩
  rw [hunion, card_union_of_disjoint hdisj, card_image_of_injective _ (Fin.succ_injective p)]
  cases s <;> simp [S₀]

private theorem card_filter_cons_step {p h k : ℕ} (s : MotzkinStep) (hs : s.nextHeight? h = some k)
    (tail : MotzkinPath p k 0) (lev i : ℕ) (step₀ : MotzkinStep) (P : ℕ → Prop)
    [DecidablePred P] :
    #(univ.filter fun t : Fin (p + 1) ↦ (t : ℕ) < i + 1 ∧
      (MotzkinPath.cons s hs tail).step t = step₀ ∧
      P (lev + levelPrefixCount (MotzkinPath.cons s hs tail) (t.1 + 1))) =
    (if s = step₀ ∧ P (lev + if s = .level then 1 else 0) then 1 else 0) +
    #(univ.filter fun t : Fin p ↦ (t : ℕ) < i ∧ tail.step t = step₀ ∧
      P ((lev + if s = .level then 1 else 0) + levelPrefixCount tail (t.1 + 1))) := by
  have hl0 : levelPrefixCount (MotzkinPath.cons s hs tail) 1 = if s = .level then 1 else 0 := by
    rw [levelPrefixCount_succ _ (Nat.succ_pos p), levelPrefixCount_zero, zero_add]
    exact congrArg (fun x ↦ if x = .level then 1 else 0) (MotzkinPath.step_cons_zero s hs tail)
  let c₀ : Prop := s = step₀ ∧ P (lev + if s = .level then 1 else 0)
  let A₀ : Finset (Fin (p + 1)) := if c₀ then {0} else ∅
  let A₁ : Finset (Fin (p + 1)) :=
    (univ.filter fun t : Fin p ↦ (t : ℕ) < i ∧ tail.step t = step₀ ∧
      P ((lev + if s = .level then 1 else 0) + levelPrefixCount tail (t.1 + 1))).image Fin.succ
  have hdisj : Disjoint A₀ A₁ := by
    dsimp [A₀]; split_ifs <;> simp [A₁, Finset.disjoint_left, Fin.succ_ne_zero]
  have hunion : (univ.filter fun t : Fin (p + 1) ↦ (t : ℕ) < i + 1 ∧
      (MotzkinPath.cons s hs tail).step t = step₀ ∧
      P (lev + levelPrefixCount (MotzkinPath.cons s hs tail) (t.1 + 1))) = A₀ ∪ A₁ := by
    ext t; refine Fin.cases ?_ (fun t' ↦ ?_) t
    · simp only [mem_filter, mem_univ, true_and, mem_union, Fin.val_zero, Nat.zero_lt_succ,
        MotzkinPath.step_cons_zero, hl0]
      by_cases h0 : c₀
      · simp only [A₀, h0, ↓reduceIte, mem_singleton, true_or, iff_true]; exact h0
      · simp only [A₀, h0, ↓reduceIte, notMem_empty, false_or]
        exact ⟨fun h ↦ (h0 h).elim, fun h ↦
          let ⟨v, _, hv⟩ := mem_image.mp h; absurd hv (Fin.succ_ne_zero v)⟩
    · simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, A₀, A₁,
        Fin.val_succ, MotzkinPath.step_cons_succ]
      have hsucc : ((t' : ℕ) + 1) + 1 = t'.succ.1 + 1 := rfl
      rw [hsucc, levelPrefixCount_cons_succ s hs tail t', ← add_assoc]
      split_ifs <;> simp only [mem_singleton, Fin.succ_ne_zero, false_or, notMem_empty] <;>
        exact ⟨fun ⟨ht, hs', hp⟩ ↦ ⟨t', ⟨Nat.lt_of_succ_lt_succ ht, hs', hp⟩, rfl⟩,
          fun ⟨v, ⟨hv, hs', hp⟩, heq⟩ ↦
            by obtain rfl := Fin.succ_injective _ heq; exact ⟨by omega, hs', hp⟩⟩
  rw [hunion, card_union_of_disjoint hdisj, card_image_of_injective _ (Fin.succ_injective p)]
  dsimp [A₀, c₀]; split_ifs <;> simp

private theorem parity_ite_add (lev a b : ℕ) :
    ((if Even lev then a + 1 else a) + b = a + ((if Even lev then 1 else 0) + b)) ∧
    ((if Even lev then a else a + 1) + b = a + ((if Odd lev then 1 else 0) + b)) := by
  rcases Nat.even_or_odd lev with he | ho
  · have hn : ¬Odd lev := Nat.not_odd_iff_even.mpr he; simp [he, hn, add_assoc]
  · have hn : ¬Even lev := Nat.not_even_iff_odd.mpr ho; simp [ho, hn, add_assoc]

private theorem isRedBlue_iff_redBluePathAux_gen :
    ∀ {p h : ℕ} (lev ub ur db dr : ℕ) (ω : MotzkinPath p h 0),
      dr ≤ ub ∧ db ≤ ur →
      ((∀ i ≤ p, redBluePrefixProp lev ub ur db dr ω i) ↔ redBluePathAux lev ub ur db dr ω = true)
  | 0, _, lev, ub, ur, db, dr, .nil _, _ => by simp [redBluePathAux, redBluePrefixProp_zero]
  | p + 1, _, lev, ub, ur, db, dr, .cons s hs tail, hinv => by
    have step_iff : ∀ ub' ur' db' dr' lev' : ℕ,
        (∀ i : ℕ, redBluePrefixProp lev ub ur db dr (.cons s hs tail) (i + 1) ↔
          redBluePrefixProp lev' ub' ur' db' dr' tail i) →
        ((∀ i ≤ p + 1, redBluePrefixProp lev ub ur db dr (.cons s hs tail) i) ↔
          (dr' ≤ ub' ∧ db' ≤ ur') ∧ redBluePathAux lev' ub' ur' db' dr' tail = true) := by
      intro ub' ur' db' dr' lev' hstep; refine ⟨fun h ↦ ?_, fun ⟨h1, ht⟩ i hi ↦ ?_⟩
      · have h1 := (redBluePrefixProp_zero lev' ub' ur' db' dr' tail).mp
          ((hstep 0).mp (h 1 (Nat.succ_le_succ (Nat.zero_le p))))
        exact ⟨h1, (isRedBlue_iff_redBluePathAux_gen lev' ub' ur' db' dr' tail h1).mp
          fun i hi ↦ (hstep i).mp (h (i + 1) (Nat.succ_le_succ hi))⟩
      · cases i with
        | zero => rw [redBluePrefixProp_zero]; exact hinv
        | succ i =>
          exact (hstep i).mpr ((isRedBlue_iff_redBluePathAux_gen lev' ub' ur' db' dr' tail h1).mpr
            ht i (Nat.le_of_succ_le_succ hi))
    have rew_step : ∀ i : ℕ, redBluePrefixProp lev ub ur db dr (.cons s hs tail) (i + 1) ↔
        ((dr + if s = .down ∧ Odd (lev + if s = .level then 1 else 0) then 1 else 0) +
          #(univ.filter fun t : Fin p ↦ (t : ℕ) < i ∧ tail.step t = .down ∧
            Odd ((lev + if s = .level then 1 else 0) + levelPrefixCount tail (t.1 + 1))) ≤
        (ub + if s = .up ∧ Even (lev + if s = .level then 1 else 0) then 1 else 0) +
          #(univ.filter fun t : Fin p ↦ (t : ℕ) < i ∧ tail.step t = .up ∧
            Even ((lev + if s = .level then 1 else 0) + levelPrefixCount tail (t.1 + 1))) ∧
        (db + if s = .down ∧ Even (lev + if s = .level then 1 else 0) then 1 else 0) +
          #(univ.filter fun t : Fin p ↦ (t : ℕ) < i ∧ tail.step t = .down ∧
            Even ((lev + if s = .level then 1 else 0) + levelPrefixCount tail (t.1 + 1))) ≤
        (ur + if s = .up ∧ Odd (lev + if s = .level then 1 else 0) then 1 else 0) +
          #(univ.filter fun t : Fin p ↦ (t : ℕ) < i ∧ tail.step t = .up ∧
            Odd ((lev + if s = .level then 1 else 0) + levelPrefixCount tail (t.1 + 1)))) :=
      fun i ↦ by
        rw [redBluePrefixProp, card_filter_cons_step s hs tail lev i .down Odd,
          card_filter_cons_step s hs tail lev i .up Even,
          card_filter_cons_step s hs tail lev i .down Even,
          card_filter_cons_step s hs tail lev i .up Odd,
          ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc]
    cases s with
    | up =>
      let ub' := if Even lev then ub + 1 else ub; let ur' := if Even lev then ur else ur + 1
      have hres := step_iff ub' ur' db dr lev fun i ↦ by
        rw [rew_step i, redBluePrefixProp]
        have hl : (MotzkinStep.up = .level) ↔ False := by decide
        have hd : (MotzkinStep.up = .down) ↔ False := by decide
        simp only [hl, hd, ↓reduceIte, false_and, true_and, add_zero]
        rw [add_assoc ub, ← (parity_ite_add lev ub _).1, add_assoc ur,
          ← (parity_ite_add lev ur _).2]
      change _ ↔ (decide (dr ≤ ub' ∧ db ≤ ur') && redBluePathAux lev ub' ur' db dr tail) = true
      rw [Bool.and_eq_true, decide_eq_true_eq]; exact hres
    | level =>
      have hres := step_iff ub ur db dr (lev + 1) fun i ↦ by
        rw [rew_step i, redBluePrefixProp]
        have hd : (MotzkinStep.level = .down) ↔ False := by decide
        have hu : (MotzkinStep.level = .up) ↔ False := by decide
        simp only [hd, hu, ↓reduceIte, false_and, add_zero]
      change _ ↔ redBluePathAux (lev + 1) ub ur db dr tail = true
      rw [hres]; exact ⟨fun ⟨_, ht⟩ ↦ ht, fun ht ↦ ⟨hinv, ht⟩⟩
    | down =>
      let db' := if Even lev then db + 1 else db; let dr' := if Even lev then dr else dr + 1
      have hres := step_iff ub ur db' dr' lev fun i ↦ by
        rw [rew_step i, redBluePrefixProp]
        have hu : (MotzkinStep.down = .up) ↔ False := by decide
        have hl : (MotzkinStep.down = .level) ↔ False := by decide
        simp only [hu, hl, ↓reduceIte, false_and, true_and, add_zero]
        rw [add_assoc dr, ← (parity_ite_add lev dr _).2, add_assoc db,
          ← (parity_ite_add lev db _).1]
      change _ ↔ (decide (dr' ≤ ub ∧ db' ≤ ur) && redBluePathAux lev ub ur db' dr' tail) = true
      rw [Bool.and_eq_true, decide_eq_true_eq]; exact hres

private theorem isRedBlue_iff_redBluePathAux {p : ℕ} (ω : MotzkinPath p 0 0) :
    IsRedBlue ω ↔ redBluePathAux 0 0 0 0 0 ω = true := by
  rw [isRedBlue_iff_forall_le, ← isRedBlue_iff_redBluePathAux_gen 0 0 0 0 0 ω ⟨le_rfl, le_rfl⟩]
  simp [redBluePrefixProp]

private def redBlueCountAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, h, _, ub, ur, db, dr => if h = 0 ∧ dr ≤ ub ∧ db ≤ ur then 1 else 0
  | p + 1, h, lev, ub, ur, db, dr =>
    let upCnt :=
      let ub' := if Even lev then ub + 1 else ub; let ur' := if Even lev then ur else ur + 1
      if dr ≤ ub' ∧ db ≤ ur' then redBlueCountAux p (h + 1) lev ub' ur' db dr else 0
    let levCnt := redBlueCountAux p h (lev + 1) ub ur db dr
    let downCnt := match h with
      | 0 => 0
      | h' + 1 =>
        let db' := if Even lev then db + 1 else db; let dr' := if Even lev then dr else dr + 1
        if dr' ≤ ub ∧ db' ≤ ur then redBlueCountAux p h' lev ub ur db' dr' else 0
    upCnt + levCnt + downCnt

private def subtypeSumEquiv {α β : Type*} (p : α ⊕ β → Prop) :
    {x : α ⊕ β // p x} ≃ {a : α // p (.inl a)} ⊕ {b : β // p (.inr b)} where
  toFun | ⟨.inl a, ha⟩ => .inl ⟨a, ha⟩ | ⟨.inr b, hb⟩ => .inr ⟨b, hb⟩
  invFun | .inl ⟨a, ha⟩ => ⟨.inl a, ha⟩ | .inr ⟨b, hb⟩ => ⟨.inr b, hb⟩
  left_inv | ⟨.inl _, _⟩ | ⟨.inr _, _⟩ => rfl
  right_inv | .inl _ | .inr _ => rfl

private theorem card_decide_and_eq {α : Type*} [Fintype α] (P : Prop) [Decidable P]
    (R Q : α → Bool) (hRQ : ∀ a, R a = true ↔ P ∧ Q a = true) :
    Fintype.card {a : α // R a = true} =
      if P then Fintype.card {a : α // Q a = true} else 0 := by
  by_cases hP : P
  · rw [ite_eq_left hP]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun a ↦ (hRQ a).trans ⟨(·.2), (⟨hP, ·⟩)⟩)
  · rw [ite_eq_right hP]; exact @Fintype.card_eq_zero _ _ ⟨fun ⟨a, ha⟩ ↦ hP ((hRQ a).mp ha).1⟩

private theorem card_motzkin_redBluePathAux :
    ∀ (p h lev ub ur db dr : ℕ),
      redBlueCountAux p h lev ub ur db dr =
        #(univ.filter fun ω : MotzkinPath p h 0 ↦ redBluePathAux lev ub ur db dr ω = true)
  | 0, h, lev, ub, ur, db, dr => by
    by_cases hh : h = 0
    · subst hh
      have hset : (univ.filter fun ω : MotzkinPath 0 0 0 ↦
          redBluePathAux lev ub ur db dr ω = true) =
          if dr ≤ ub ∧ db ≤ ur then {.nil 0} else ∅ := by
        ext ω; cases ω; by_cases hle : dr ≤ ub ∧ db ≤ ur <;> simp [redBluePathAux, hle]
      rw [hset]; by_cases hle : dr ≤ ub ∧ db ≤ ur <;> simp [redBlueCountAux, hle]
    · have hemp : IsEmpty (MotzkinPath 0 h 0) := ⟨fun ω ↦ by cases ω; exact hh rfl⟩
      simp [redBlueCountAux, hh, Finset.univ_eq_empty]
  | p + 1, h, lev, ub, ur, db, dr => by
    let ub' := if Even lev then ub + 1 else ub; let ur' := if Even lev then ur else ur + 1
    have hup : Fintype.card {ω : MotzkinPath p (h + 1) 0 //
        redBluePathAux lev ub ur db dr (.cons .up rfl ω) = true} =
        if dr ≤ ub' ∧ db ≤ ur' then redBlueCountAux p (h + 1) lev ub' ur' db dr else 0 := by
      have h1 := card_decide_and_eq (dr ≤ ub' ∧ db ≤ ur')
        (fun ω : MotzkinPath p (h + 1) 0 ↦ redBluePathAux lev ub ur db dr (.cons .up rfl ω))
        (redBluePathAux lev ub' ur' db dr) fun ω ↦ by
          change (decide (dr ≤ ub' ∧ db ≤ ur') && redBluePathAux lev ub' ur' db dr ω) = true ↔ _
          rw [Bool.and_eq_true, decide_eq_true_eq]
      rw [h1, Fintype.card_subtype, ← card_motzkin_redBluePathAux]
    have hlev : Fintype.card {ω : MotzkinPath p h 0 //
        redBluePathAux lev ub ur db dr (.cons .level rfl ω) = true} =
        redBlueCountAux p h (lev + 1) ub ur db dr := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl :
          {ω : MotzkinPath p h 0 // redBluePathAux lev ub ur db dr (.cons .level rfl ω) = true} ≃
            {ω : MotzkinPath p h 0 // redBluePathAux (lev + 1) ub ur db dr ω = true}),
        Fintype.card_subtype, ← card_motzkin_redBluePathAux]
    let e := MotzkinPath.equivSuccLeft p h 0
    let P : MotzkinPath (p + 1) h 0 → Prop := fun ω ↦ redBluePathAux lev ub ur db dr ω = true
    let eLeft : {ω // P ω} ≃
        {ω' : MotzkinPath p (h + 1) 0 // P (.cons .up (MotzkinStep.nextHeight?_up h) ω')} ⊕
          {y // P (e.symm (.inr y))} :=
      ((Equiv.subtypeEquiv e fun ω ↦ by simp only [P, Equiv.symm_apply_apply]).trans
        (subtypeSumEquiv (fun y ↦ P (e.symm y)))).trans
        (Equiv.sumCongr (Equiv.subtypeEquivRight fun ω' ↦ by
          rw [MotzkinPath.equivSuccLeft_symm_inl]) (Equiv.refl _))
    rw [← Fintype.card_subtype]
    cases h with
    | zero =>
      let eSub := eLeft.trans (Equiv.sumCongr (Equiv.refl _)
        ((subtypeSumEquiv (fun y ↦ P (e.symm (.inr y)))).trans
          (Equiv.sumCongr (Equiv.subtypeEquivRight fun ω' ↦ by
            rw [MotzkinPath.equivSuccLeft_symm_inr_inl]) (Equiv.refl _))))
      have hcard0 : Fintype.card {x : Empty // P (e.symm (.inr (.inr x)))} = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun ⟨x, _⟩ ↦ Empty.elim x⟩
      rw [Fintype.card_congr eSub, Fintype.card_sum, Fintype.card_sum, hup, hlev, hcard0, add_zero]
      rfl
    | succ h' =>
      let db' := if Even lev then db + 1 else db; let dr' := if Even lev then dr else dr + 1
      let eSub := eLeft.trans (Equiv.sumCongr (Equiv.refl _)
        ((subtypeSumEquiv (fun y ↦ P (e.symm (.inr y)))).trans
          (Equiv.sumCongr
            (Equiv.subtypeEquivRight fun ω' ↦ by rw [MotzkinPath.equivSuccLeft_symm_inr_inl])
            (Equiv.subtypeEquivRight fun ω' ↦ by rw [MotzkinPath.equivSuccLeft_symm_inr_inr]))))
      have hdown : Fintype.card {ω : MotzkinPath p h' 0 //
          redBluePathAux lev ub ur db dr
            (.cons .down (MotzkinStep.nextHeight?_down_succ h') ω) = true} =
          if dr' ≤ ub ∧ db' ≤ ur then redBlueCountAux p h' lev ub ur db' dr' else 0 := by
        have h1 := card_decide_and_eq (dr' ≤ ub ∧ db' ≤ ur)
          (fun ω : MotzkinPath p h' 0 ↦ redBluePathAux lev ub ur db dr
            (.cons .down (MotzkinStep.nextHeight?_down_succ h') ω))
          (redBluePathAux lev ub ur db' dr') fun ω ↦ by
            change (decide (dr' ≤ ub ∧ db' ≤ ur) &&
              redBluePathAux lev ub ur db' dr' ω) = true ↔ _
            rw [Bool.and_eq_true, decide_eq_true_eq]
        rw [h1, Fintype.card_subtype, ← card_motzkin_redBluePathAux]
      rw [Fintype.card_congr eSub, Fintype.card_sum, Fintype.card_sum, hup, hlev, hdown,
        ← add_assoc]
      rfl

/-- Number of Motzkin paths of length `p` (from height `0` to `0`) satisfying the red--blue rule
(`a_p` in §8.1.3, `L2369`). -/
def redBlueMotzkinCount (p : ℕ) : ℕ :=
  redBlueCountAux p 0 0 0 0 0 0

/-- `redBlueMotzkinCount p` equals the cardinality of red--blue Motzkin paths of length `p`. -/
theorem card_redBlue_motzkinPath_eq (p : ℕ) :
    Fintype.card {ω : MotzkinPath p 0 0 // IsRedBlue ω} = redBlueMotzkinCount p := by
  rw [redBlueMotzkinCount, card_motzkin_redBluePathAux, Fintype.card_subtype]
  congr 1; ext ω; simp [isRedBlue_iff_redBluePathAux]

/-- Whether a permutation `π : Equiv.Perm (Fin n)` has an increasing subsequence of length `4`. -/
def HasIncreasingFour {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ i₁ i₂ i₃ i₄ : Fin n,
    i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧ π i₁ < π i₂ ∧ π i₂ < π i₃ ∧ π i₃ < π i₄

/-- Decidability instance for `HasIncreasingFour`. -/
scoped instance instDecidableHasIncreasingFour {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Decidable (HasIncreasingFour π) :=
  inferInstanceAs (Decidable (∃ i₁ i₂ i₃ i₄ : Fin n,
    i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧ π i₁ < π i₂ ∧ π i₂ < π i₃ ∧ π i₃ < π i₄))

/-- Number of permutations in `S_n` whose longest increasing subsequence has length `≤ 3`
(`OEIS A005802`). -/
def permLisLeThreeCount (n : ℕ) : ℕ :=
  #((univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ ¬ HasIncreasingFour π)

private theorem permLisLeThreeCount_eq_factorial {n : ℕ} (hn : n ≤ 3) :
    permLisLeThreeCount n = n.factorial := by
  have hno : ∀ π : Equiv.Perm (Fin n), ¬ HasIncreasingFour π := by
    rintro π ⟨i₁, i₂, i₃, i₄, h₁₂, h₂₃, h₃₄, _⟩; omega
  simp [permLisLeThreeCount, hno, Fintype.card_perm]

/-- Standard block arc `(i, j)` in a partition `P` of `Finset.univ : Finset (Fin n)`:
`i < j`, `i, j ∈ B` for some `B ∈ P.parts`, and no intermediate `k` (`i < k < j`) lies in `B`. -/
def IsPartitionArc {n : ℕ} (P : Finpartition (univ : Finset (Fin n))) (i j : Fin n) : Prop :=
  i < j ∧ ∃ B ∈ P.parts, i ∈ B ∧ j ∈ B ∧ ∀ k : Fin n, i < k → k < j → k ∉ B

/-- Decidability instance for `IsPartitionArc`. -/
scoped instance instDecidableIsPartitionArc {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (i j : Fin n) : Decidable (IsPartitionArc P i j) :=
  inferInstanceAs (Decidable (i < j ∧ ∃ B ∈ P.parts,
    i ∈ B ∧ j ∈ B ∧ ∀ k : Fin n, i < k → k < j → k ∉ B))

/-- A `2`-coloring `c : Fin n × Fin n → Bool` of the standard arcs of `P` is **noncrossing** if no
two monochromatic arcs cross (`i < k < j < l` with `c (i, j) = c (k, l)`). -/
def IsNoncrossingArcColoring {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (c : Fin n × Fin n → Bool) : Prop :=
  (∀ p : Fin n × Fin n, ¬ IsPartitionArc P p.1 p.2 → c p = false) ∧
    ∀ i j k l : Fin n,
      IsPartitionArc P i j → IsPartitionArc P k l →
      i < k → k < j → j < l → c (i, j) ≠ c (k, l)

/-- Decidability instance for `IsNoncrossingArcColoring`. -/
scoped instance instDecidableIsNoncrossingArcColoring {n : ℕ}
    (P : Finpartition (univ : Finset (Fin n))) (c : Fin n × Fin n → Bool) :
    Decidable (IsNoncrossingArcColoring P c) :=
  inferInstanceAs (Decidable ((∀ p : Fin n × Fin n, ¬ IsPartitionArc P p.1 p.2 → c p = false) ∧
    ∀ i j k l : Fin n, IsPartitionArc P i j → IsPartitionArc P k l →
      i < k → k < j → j < l → c (i, j) ≠ c (k, l)))

/-- Number of `2`-colored noncrossing set partitions of `[n]` (`OEIS A216947`). -/
def twoColoredNoncrossingPartitionCount (n : ℕ) : ℕ :=
  ∑ P : Finpartition (univ : Finset (Fin n)),
    #((univ : Finset (Fin n × Fin n → Bool)).filter fun c ↦ IsNoncrossingArcColoring P c)

private theorem card_noncrossingArcColoring_of_le_three {n : ℕ} (hn : n ≤ 3)
    (P : Finpartition (univ : Finset (Fin n))) :
    #((univ : Finset (Fin n × Fin n → Bool)).filter fun c ↦ IsNoncrossingArcColoring P c) =
      2 ^ #(univ.filter fun p : Fin n × Fin n ↦ IsPartitionArc P p.1 p.2) := by
  let A := univ.filter fun p : Fin n × Fin n ↦ IsPartitionArc P p.1 p.2
  have heq : ((univ : Finset (Fin n × Fin n → Bool)).filter fun c ↦
      IsNoncrossingArcColoring P c) =
      univ.filter fun c : Fin n × Fin n → Bool ↦ ∀ p ∉ A, c p = false := by
    refine Finset.ext fun c ↦ ?_; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h p hp ↦ h.1 p (by simpa [A] using hp),
      fun h ↦ ⟨fun p hp ↦ h p (by simpa [A] using hp), fun i j k l _ _ h₁ h₂ h₃ ↦ by omega⟩⟩
  rw [heq, ← Fintype.card_subtype]
  have e : {c : Fin n × Fin n → Bool // ∀ p ∉ A, c p = false} ≃ (A → Bool) :=
    { toFun := fun ⟨c, _⟩ p ↦ c p.1
      invFun := fun f ↦ ⟨fun p ↦ if hp : p ∈ A then f ⟨p, hp⟩ else false,
        fun p hp ↦ dite_eq_right (fun h ↦ (hp h).elim)⟩
      left_inv := fun ⟨c, hc⟩ ↦
        Subtype.ext (funext fun p ↦ by by_cases hp : p ∈ A <;> simp [hp, hc])
      right_inv := fun f ↦ funext fun ⟨p, hp⟩ ↦ by simp [hp] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

private theorem parts_mem_eq_of_eq_univ {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    {B : Finset (Fin n)} (hB : B ∈ P.parts) (hBuniv : B = univ) : P.parts = {univ} := by
  ext C; refine ⟨fun hC ↦ ?_, fun hC ↦ by rw [mem_singleton.mp hC]; exact hBuniv ▸ hB⟩
  by_cases hCu : C = univ; · exact mem_singleton.mpr hCu
  have hne : C ≠ ∅ := by simpa [Finset.bot_eq_empty] using P.ne_bot hC
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  exact False.elim <| (Finset.disjoint_left.mp
    (P.supIndep.pairwiseDisjoint hC hB (by rw [hBuniv]; exact hCu)) hx) (hBuniv ▸ mem_univ x)

private theorem twoColoredNoncrossingPartitionCount_one :
    twoColoredNoncrossingPartitionCount 1 = 1 := by
  let P₀ : Finpartition (univ : Finset (Fin 1)) :=
    { parts := {univ}, supIndep := by simp, sup_parts := by simp, bot_notMem := by decide }
  have huniq : ∀ P : Finpartition (univ : Finset (Fin 1)), P = P₀ := fun P ↦ Finpartition.ext <| by
    obtain ⟨B, hB, h0B⟩ := P.exists_mem (mem_univ (0 : Fin 1))
    exact parts_mem_eq_of_eq_univ P hB (by ext x; rw [Fin.eq_zero x]; simp [h0B])
  rw [twoColoredNoncrossingPartitionCount,
    Fintype.sum_eq_single P₀ (fun P hP ↦ (hP (huniq P)).elim),
    card_noncrossingArcColoring_of_le_three (by decide)]
  have hemp : (univ.filter fun p : Fin 1 × Fin 1 ↦ IsPartitionArc P₀ p.1 p.2) = ∅ := by
    ext ⟨i, j⟩; fin_cases i; fin_cases j; simp [IsPartitionArc]
  rw [hemp, card_empty, pow_zero]

private theorem twoColoredNoncrossingPartitionCount_two :
    twoColoredNoncrossingPartitionCount 2 = 3 := by
  let P₁ : Finpartition (univ : Finset (Fin 2)) :=
    { parts := {({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))}
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun a ha b hb hab ↦ by
        rcases mem_insert.mp (mem_coe.mp ha) with rfl | ha' <;>
          rcases mem_insert.mp (mem_coe.mp hb) with rfl | hb' <;>
          first | exact absurd rfl hab | rw [mem_singleton.mp hb']; decide |
            rw [mem_singleton.mp ha']; decide |
            (rw [mem_singleton.mp ha', mem_singleton.mp hb'] at hab; exact absurd rfl hab)
      sup_parts := by ext x; fin_cases x <;> simp, bot_notMem := by decide }
  let P₂ : Finpartition (univ : Finset (Fin 2)) :=
    { parts := {univ}, supIndep := by simp, sup_parts := by simp, bot_notMem := by decide }
  have h12 : P₁ ≠ P₂ := fun h ↦ absurd (congrArg Finpartition.parts h) (by decide)
  have hall : (univ : Finset (Finpartition (univ : Finset (Fin 2)))) = {P₁, P₂} := by
    ext P; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    obtain ⟨B₀, hB₀, h0B⟩ := P.exists_mem (mem_univ (0 : Fin 2))
    by_cases h1B : (1 : Fin 2) ∈ B₀
    · exact Or.inr (Finpartition.ext (parts_mem_eq_of_eq_univ P hB₀
        (by ext x; fin_cases x <;> simp [h0B, h1B])))
    · left; apply Finpartition.ext
      have hB₀_eq : B₀ = {0} := by ext x; fin_cases x <;> simp [h0B, h1B]
      obtain ⟨B₁, hB₁, h1B₁⟩ := P.exists_mem (mem_univ (1 : Fin 2))
      have h0nB₁ : (0 : Fin 2) ∉ B₁ := fun h0 ↦ (Finset.disjoint_left.mp
        (P.supIndep.pairwiseDisjoint hB₀ hB₁ (fun heq ↦ h1B (heq ▸ h1B₁))) h0B) h0
      have hB₁_eq : B₁ = {1} := by ext x; fin_cases x <;> simp [h0nB₁, h1B₁]
      ext C; constructor
      · intro hC
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr
          (by simpa [Finset.bot_eq_empty] using P.ne_bot hC)
        fin_cases x <;> by_contra hnot
        · exact (Finset.disjoint_left.mp (P.supIndep.pairwiseDisjoint hC hB₀
            (fun heq ↦ hnot (by simp [heq, hB₀_eq, P₁]))) hx) h0B
        · exact (Finset.disjoint_left.mp (P.supIndep.pairwiseDisjoint hC hB₁
            (fun heq ↦ hnot (by simp [heq, hB₁_eq, P₁]))) hx) h1B₁
      · rintro hC; rcases mem_insert.mp hC with rfl | hC
        · exact hB₀_eq ▸ hB₀
        · rw [mem_singleton.mp hC]; exact hB₁_eq ▸ hB₁
  change ∑ P ∈ (univ : Finset (Finpartition (univ : Finset (Fin 2)))), _ = 3
  rw [hall, sum_pair h12, card_noncrossingArcColoring_of_le_three (by decide),
    card_noncrossingArcColoring_of_le_three (by decide)]
  have ha1 : (univ.filter fun p : Fin 2 × Fin 2 ↦ IsPartitionArc P₁ p.1 p.2) = ∅ := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [IsPartitionArc, P₁]
  have ha2 : (univ.filter fun p : Fin 2 × Fin 2 ↦ IsPartitionArc P₂ p.1 p.2) = {(0, 1)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [IsPartitionArc, P₂]
  rw [ha1, ha2, card_empty, card_singleton]; norm_num

/-- Agreement of odd/even red--blue Motzkin counts with OEIS `A005802` (`1234`-avoiding
permutations) and OEIS `A216947` (`2`-colored noncrossing set partitions) at index `n ≥ 1`. -/
def RedBlueMotzkinMatchesOeisAt (n : ℕ) : Prop :=
  redBlueMotzkinCount (2 * n - 1) = permLisLeThreeCount n ∧
    redBlueMotzkinCount (2 * n) = twoColoredNoncrossingPartitionCount n

/-- Base-case verification of `RedBlueMotzkinMatchesOeisAt` at `n = 1`. -/
theorem redBlueMotzkinMatchesOeisAt_one : RedBlueMotzkinMatchesOeisAt 1 :=
  ⟨by rw [show 2 * 1 - 1 = 1 from rfl, permLisLeThreeCount_eq_factorial (by decide)]; rfl,
   by rw [show 2 * 1 = 2 from rfl, twoColoredNoncrossingPartitionCount_one]; rfl⟩

/-- Verification of `RedBlueMotzkinMatchesOeisAt` at `n = 2`. -/
theorem redBlueMotzkinMatchesOeisAt_two : RedBlueMotzkinMatchesOeisAt 2 :=
  ⟨by rw [show 2 * 2 - 1 = 3 from rfl, permLisLeThreeCount_eq_factorial (by decide)]; rfl,
   by rw [show 2 * 2 = 4 from rfl, twoColoredNoncrossingPartitionCount_two]; rfl⟩

/-- Explicit smallest red--blue Motzkin path (`UHUHDHD` of length `7`) that does not come from
any cycle Petrie matrix (Remark in `sec:proofMotzkin`, `L1954`). -/
def uhuhdhdMotzkinPath : MotzkinPath 7 0 0 :=
  .cons .up (MotzkinStep.nextHeight?_up 0) <| .cons .level (MotzkinStep.nextHeight?_level 1) <|
  .cons .up (MotzkinStep.nextHeight?_up 1) <| .cons .level (MotzkinStep.nextHeight?_level 2) <|
  .cons .down (MotzkinStep.nextHeight?_down_succ 1) <|
  .cons .level (MotzkinStep.nextHeight?_level 1) <|
  .cons .down (MotzkinStep.nextHeight?_down_succ 0) <| .nil 0

/-- **Remark (`sec:proofMotzkin`, `L1954`)**: `uhuhdhdMotzkinPath` (`UHUHDHD`) satisfies
`IsRedBlue`, yet does not arise from any `9 × 8` cycle Petrie matrix. -/
theorem exists_isRedBlue_not_cyclePetrieMotzkinPath :
    ∃ ω : MotzkinPath 7 0 0, IsRedBlue ω ∧
      ¬ ∃ A : Matrix (Fin 9) (Fin 8) ℤ, ∃ hA : IsCyclePetrieMatrix A,
        cyclePetrieMotzkinPath hA = ω := by
  refine ⟨uhuhdhdMotzkinPath, (isRedBlue_iff_redBluePathAux uhuhdhdMotzkinPath).mpr rfl, ?_⟩
  rintro ⟨A, hA, heq⟩
  have hrb := (exists_isCyclePetrieMatrix_eq_iff uhuhdhdMotzkinPath).mp ⟨A, hA, heq⟩
  have hrow : ∀ r ∈ ({2, 3} : Finset (Fin 9)),
      (fun j : Fin 8 ↦ matrixOfMotzkinPath uhuhdhdMotzkinPath r j) =
        intervalVec (1 : Fin 9) 5 := fun r hr ↦ funext fun j ↦ by
    rw [matrixOfMotzkinPath_apply, intervalVec_of_le (by decide)]
    fin_cases hr <;> fin_cases j <;> decide
  have hep2 := petrieMatrixEndpoints_eq_of_lt (matrixOfMotzkinPath uhuhdhdMotzkinPath) 2
    (by decide : (1 : Fin 9) < 5) (hrow 2 (by simp))
  have hep3 := petrieMatrixEndpoints_eq_of_lt (matrixOfMotzkinPath uhuhdhdMotzkinPath) 3
    (by decide : (1 : Fin 9) < 5) (hrow 3 (by simp))
  exact absurd (petrieMatrixEndpoints_injective_of_one_le (by omega : 1 ≤ 7) hrb
    (hep2.trans hep3.symm)) (by decide)

end RedBlueMotzkinOEIS

end Papers.arxiv_2509_16872
