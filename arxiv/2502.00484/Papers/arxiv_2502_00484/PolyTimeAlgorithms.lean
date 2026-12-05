module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Gourvès, Michael Lampis, Nikolaos
   Melissinos, Aris Pagourtzis, "Satisfactory Budget Division", arXiv:2502.00484,
   https://arxiv.org/abs/2502.00484. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00484.ThreeAgents
public import Papers.arxiv_2502_00484.SatisfyingAllClasses
public import Papers.arxiv_2502_00484.ComputationalModel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certified Polynomial-Time Algorithm for Three Agents at Threshold `τ = m / 2`

This module completes the certified multi-tape Turing-machine polynomial-time solver for
**Theorem 3** of Gourvès, Lampis, Melissinos, and Pagourtzis, *Satisfactory Budget Division*
(`arXiv:2502.00484`).

## Main definitions

* `solveThreeAgentsHalf` — polynomial-time constructive solver for rational budget-division
  instances with at most `3` agents at threshold `τ = m / 2`, combining Proposition 1 (`m ≤ 2`),
  the 7-region coloring and balanced pairing algorithm of Appendix 7.2 (`m = 2k + 1 ≥ 3`), and
  the parity reduction of Observation 6 (`m = 2k + 2 ≥ 4`).

## Main results

* `computableInPolyTime_solveThreeAgentsHalf`, `solveThreeAgentsHalf_spec`,
  `threeAgents_half_exists_and_polyTime` — **Theorem 3** (`\label{thm3}`,
  `techreport.tex:704-705, 1496-1766`): for `τ = m / 2` and `3` agents, a budget-feasible solution
  satisfying all agents always exists and can be constructed in polynomial time.
-/

public section

namespace Papers.arxiv_2502_00484

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.Complexity
open scoped BigOperators

/-! ### Part 1: Certified polynomial-time solver for Theorem 3 (`n = 3, τ = m / 2`) -/

/-- Unary 3-tuple encoding of a column permutation `π : Fin 3 → Fin 3` as `((π 0, π 1), π 2)`. -/
private abbrev PermCode : Type := (ℕ × ℕ) × ℕ

private def encPermCode : PermCode ↪ List Bool :=
  encPair (encPair encUnary encUnary) encUnary

private def natToFin3 : ℕ → Fin 3
  | 0 => 0
  | 1 => 1
  | _ => 2

private lemma natToFin3_val (a : Fin 3) : natToFin3 a.val = a := by
  fin_cases a <;> rfl

private def decodePerm (p : PermCode) : Fin 3 → Fin 3 :=
  colPerm (natToFin3 p.1.1) (natToFin3 p.1.2) (natToFin3 p.2)

private def permCodeAt (p : PermCode) (c : ℕ) : ℕ :=
  if c == 0 then p.1.1 else if c == 1 then p.1.2 else p.2

private lemma natToFin3_permCodeAt (p : PermCode) (c : Fin 3) :
    natToFin3 (permCodeAt p c.val) = decodePerm p c := by
  fin_cases c <;> rfl

private def encodeRemPairList : RemPair ℕ → List (ℕ × PermCode)
  | .q2q3 j₂ j₃ => [(j₂, ((1, 0), 2)), (j₃, ((2, 1), 0))]
  | .q2q1 j₂ j₁ => [(j₂, ((1, 2), 0)), (j₁, ((0, 1), 2))]
  | .q1q3 j₁ j₃ => [(j₁, ((2, 0), 1)), (j₃, ((1, 2), 0))]
  | .anyQ7 j j₇ => [(j, ((0, 1), 2)), (j₇, ((0, 1), 2))]

private lemma map_decode_encodeRemPairList (p : RemPair ℕ) :
    (encodeRemPairList p).map (fun q => (q.1, decodePerm q.2)) =
      [(remPairPerms p).1, (remPairPerms p).2] := by
  cases p <;> rfl

/-- Iterative state for `pairRemaining`: four remaining region lists `((r1, r2), (r3, r7))` and
accumulated column-permutation assignments. -/
private abbrev PairState : Type :=
  ((List ℕ × List ℕ) × (List ℕ × List ℕ)) × List (ℕ × PermCode)

private def encPairState : PairState ↪ List Bool :=
  encPair
    (encPair (encPair (encList encUnary) (encList encUnary))
             (encPair (encList encUnary) (encList encUnary)))
    (encList (encPair encUnary encPermCode))

/-- One step of the iterative balanced-pairing algorithm from Figure 2 (`techreport.tex:1677-1726`),
matching `pairRemaining` branch-for-branch. -/
private def pairStep (st : PairState) : PairState :=
  let r1 := st.1.1.1
  let r2 := st.1.1.2
  let r3 := st.1.2.1
  let r7 := st.1.2.2
  let acc := st.2
  if decide (r2.length ≤ r1.length) && decide (r3.length ≤ r1.length) then
    if decide (1 ≤ r1.length) then
      if decide (r3.length ≤ r2.length) then
        if decide (1 ≤ r2.length) then
          (((r1.drop 1, r2.drop 1), (r3, r7)),
            acc ++ [(r2.headD 0, ((1, 2), 0)), (r1.headD 0, ((0, 1), 2))])
        else if decide (1 ≤ r7.length) then
          (((r1.drop 1, []), (r3, r7.drop 1)),
            acc ++ [(r1.headD 0, ((0, 1), 2)), (r7.headD 0, ((0, 1), 2))])
        else st
      else if decide (1 ≤ r3.length) then
        (((r1.drop 1, r2), (r3.drop 1, r7)),
          acc ++ [(r1.headD 0, ((2, 0), 1)), (r3.headD 0, ((1, 2), 0))])
      else st
    else if decide (2 ≤ r7.length) then
      ((([], []), ([], r7.drop 2)),
        acc ++ [(r7.getD 0 0, ((0, 1), 2)), (r7.getD 1 0, ((0, 1), 2))])
    else st
  else if decide (r1.length ≤ r2.length) && decide (r3.length ≤ r2.length) then
    if decide (1 ≤ r2.length) then
      if decide (r3.length ≤ r1.length) then
        if decide (1 ≤ r1.length) then
          (((r1.drop 1, r2.drop 1), (r3, r7)),
            acc ++ [(r2.headD 0, ((1, 2), 0)), (r1.headD 0, ((0, 1), 2))])
        else if decide (1 ≤ r7.length) then
          ((([], r2.drop 1), (r3, r7.drop 1)),
            acc ++ [(r2.headD 0, ((0, 1), 2)), (r7.headD 0, ((0, 1), 2))])
        else st
      else if decide (1 ≤ r3.length) then
        (((r1, r2.drop 1), (r3.drop 1, r7)),
          acc ++ [(r2.headD 0, ((1, 0), 2)), (r3.headD 0, ((2, 1), 0))])
      else st
    else st
  else if decide (1 ≤ r3.length) then
    if decide (r2.length ≤ r1.length) then
      if decide (1 ≤ r1.length) then
        (((r1.drop 1, r2), (r3.drop 1, r7)),
          acc ++ [(r1.headD 0, ((2, 0), 1)), (r3.headD 0, ((1, 2), 0))])
      else if decide (1 ≤ r7.length) then
        ((([], r2), (r3.drop 1, r7.drop 1)),
          acc ++ [(r3.headD 0, ((0, 1), 2)), (r7.headD 0, ((0, 1), 2))])
      else st
    else if decide (1 ≤ r2.length) then
      (((r1, r2.drop 1), (r3.drop 1, r7)),
        acc ++ [(r2.headD 0, ((1, 0), 2)), (r3.headD 0, ((2, 1), 0))])
    else st
  else st

private lemma length_encPermCode_le {p : PermCode}
    (h1 : p.1.1 ≤ 2) (h2 : p.1.2 ≤ 2) (h3 : p.2 ≤ 2) :
    (encPermCode p).length ≤ 17 := by
  simp only [encPermCode, encPair_apply, List.length_append, length_frame, encUnary_apply,
    List.length_replicate]
  omega

private lemma length_encPairState_eq (r1 r2 r3 r7 : List ℕ) (acc : List (ℕ × PermCode)) :
    (encPairState (((r1, r2), (r3, r7)), acc)).length =
      8 * (encList encUnary r1).length +
      4 * (encList encUnary r2).length +
      4 * (encList encUnary r3).length +
      2 * (encList encUnary r7).length +
      (encList (encPair encUnary encPermCode) acc).length + 9 := by
  simp only [encPairState, encPair_apply, List.length_append, length_frame]
  omega

private lemma length_encAcc_append_two (acc : List (ℕ × PermCode)) (x y : ℕ) (p q : PermCode)
    (hp : (encPermCode p).length ≤ 17) (hq : (encPermCode q).length ≤ 17) :
    (encList (encPair encUnary encPermCode) (acc ++ [(x, p), (y, q)])).length ≤
      (encList (encPair encUnary encPermCode) acc).length + 4 * x + 4 * y + 74 := by
  simp only [encList_append, encList_cons, encList_nil, encPair_apply, List.length_append,
    length_frame, encUnary_apply, List.length_replicate, List.length_nil]
  omega

private lemma length_encList_unary_cons (a : ℕ) (xs : List ℕ) :
    (encList encUnary (a :: xs)).length = 2 * a + 1 + (encList encUnary xs).length := by
  simp [encList_cons, length_frame, encUnary_apply]

/-- Constant additive encoding-size bound for `pairStep`: every popped index releases at least
`4 * a + 2` bits from the framed queue tuple and appends at most `4 * a + 37` bits to the
accumulator list. -/
private lemma pairStep_bounded_growth (st : PairState) :
    (encPairState (pairStep st)).length ≤ (encPairState st).length + 80 := by
  rcases st with ⟨⟨⟨r1, r2⟩, ⟨r3, r7⟩⟩, acc⟩
  have hp120 : (encPermCode ((1, 2), 0)).length ≤ 17 :=
    length_encPermCode_le (by decide) le_rfl (by decide)
  have hp012 : (encPermCode ((0, 1), 2)).length ≤ 17 :=
    length_encPermCode_le (by decide) (by decide) le_rfl
  have hp201 : (encPermCode ((2, 0), 1)).length ≤ 17 :=
    length_encPermCode_le le_rfl (by decide) (by decide)
  have hp102 : (encPermCode ((1, 0), 2)).length ≤ 17 :=
    length_encPermCode_le (by decide) (by decide) le_rfl
  have hp210 : (encPermCode ((2, 1), 0)).length ≤ 17 :=
    length_encPermCode_le le_rfl (by decide) (by decide)
  unfold pairStep
  dsimp only
  split_ifs with c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18
  · rcases r1 with _ | ⟨a, r1'⟩; · simp at c2
    rcases r2 with _ | ⟨b, r2'⟩; · simp at c4
    have hacc := length_encAcc_append_two acc b a _ _ hp120 hp012
    simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons, length_encPairState_eq,
      length_encList_unary_cons] at hacc ⊢; omega
  · rcases r1 with _ | ⟨a, r1'⟩; · simp at c2
    rcases r7 with _ | ⟨d, r7'⟩; · simp at c5
    have hacc := length_encAcc_append_two acc a d _ _ hp012 hp012
    simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons, length_encPairState_eq,
      length_encList_unary_cons, encList_nil, List.length_nil] at hacc ⊢; omega
  · omega
  · rcases r1 with _ | ⟨a, r1'⟩; · simp at c2
    rcases r3 with _ | ⟨c, r3'⟩; · simp at c6
    have hacc := length_encAcc_append_two acc a c _ _ hp201 hp120
    simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons, length_encPairState_eq,
      length_encList_unary_cons] at hacc ⊢; omega
  · omega
  · rcases r7 with _ | ⟨d₁, _ | ⟨d₂, r7'⟩⟩
    · simp at c7
    · simp at c7
    · have hacc := length_encAcc_append_two acc d₁ d₂ _ _ hp012 hp012
      simp only [List.drop_succ_cons, List.drop_zero, List.getD_cons_zero, List.getD_cons_succ,
        length_encPairState_eq, length_encList_unary_cons, encList_nil, List.length_nil] at hacc ⊢
      omega
  · omega
  · rcases r2 with _ | ⟨b, r2'⟩; · simp at c9
    rcases r1 with _ | ⟨a, r1'⟩; · simp at c11
    have hacc := length_encAcc_append_two acc b a _ _ hp120 hp012
    simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons, length_encPairState_eq,
      length_encList_unary_cons] at hacc ⊢; omega
  · rcases r2 with _ | ⟨b, r2'⟩; · simp at c9
    rcases r7 with _ | ⟨d, r7'⟩; · simp at c12
    have hacc := length_encAcc_append_two acc b d _ _ hp012 hp012
    simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons, length_encPairState_eq,
      length_encList_unary_cons, encList_nil, List.length_nil] at hacc ⊢; omega
  · omega
  · rcases r2 with _ | ⟨b, r2'⟩; · simp at c9
    rcases r3 with _ | ⟨c, r3'⟩; · simp at c13
    have hacc := length_encAcc_append_two acc b c _ _ hp102 hp210
    simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons, length_encPairState_eq,
      length_encList_unary_cons] at hacc ⊢; omega
  · omega
  · omega
  · rcases r3 with _ | ⟨c, r3'⟩; · simp at c14
    rcases r1 with _ | ⟨a, r1'⟩; · simp at c16
    have hacc := length_encAcc_append_two acc a c _ _ hp201 hp120
    simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons, length_encPairState_eq,
      length_encList_unary_cons] at hacc ⊢; omega
  · rcases r3 with _ | ⟨c, r3'⟩; · simp at c14
    rcases r7 with _ | ⟨d, r7'⟩; · simp at c17
    have hacc := length_encAcc_append_two acc c d _ _ hp012 hp012
    simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons, length_encPairState_eq,
      length_encList_unary_cons, encList_nil, List.length_nil] at hacc ⊢; omega
  · omega
  · rcases r3 with _ | ⟨c, r3'⟩; · simp at c14
    rcases r2 with _ | ⟨b, r2'⟩; · simp at c18
    have hacc := length_encAcc_append_two acc b c _ _ hp102 hp210
    simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons, length_encPairState_eq,
      length_encList_unary_cons] at hacc ⊢; omega
  · omega
  · omega

private lemma computableInPolyTime_pairStep :
    ComputableInPolyTime pairStep encPairState encPairState := by
  have hr1 : ComputableInPolyTime (fun st : PairState => st.1.1.1) encPairState (encList encUnary)
    :=
    (fst _ _).fst'.fst'
  have hr2 : ComputableInPolyTime (fun st : PairState => st.1.1.2) encPairState (encList encUnary)
    :=
    (fst _ _).fst'.snd'
  have hr3 : ComputableInPolyTime (fun st : PairState => st.1.2.1) encPairState (encList encUnary)
    :=
    (fst _ _).snd'.fst'
  have hr7 : ComputableInPolyTime (fun st : PairState => st.1.2.2) encPairState (encList encUnary)
    :=
    (fst _ _).snd'.snd'
  have hacc : ComputableInPolyTime (fun st : PairState => st.2) encPairState
      (encList (encPair encUnary encPermCode)) := snd _ _
  have hl1 := (length_list encUnary).comp hr1
  have hl2 := (length_list encUnary).comp hr2
  have hl3 := (length_list encUnary).comp hr3
  have hl7 := (length_list encUnary).comp hr7
  have hd1 := listDropWithInput hr1 (const 1)
  have hd2 := listDropWithInput hr2 (const 1)
  have hd3 := listDropWithInput hr3 (const 1)
  have hd7 := listDropWithInput hr7 (const 1)
  have hd7_2 := listDropWithInput hr7 (const 2)
  have hh1 := listHeadDWithInput hr1 (const 0)
  have hh2 := listHeadDWithInput hr2 (const 0)
  have hh3 := listHeadDWithInput hr3 (const 0)
  have hh7 := listHeadDWithInput hr7 (const 0)
  have hg70 := listGetDWithInput hr7 (const 0) 0
  have hg71 := listGetDWithInput hr7 (const 1) 0
  have hnil : ComputableInPolyTime (fun _ : PairState => ([] : List ℕ))
      encPairState (encList encUnary) := const []
  have mkSt : ∀ {f1 f2 f3 f7 : PairState → List ℕ} {fx fy : PairState → ℕ} (p q : PermCode),
      ComputableInPolyTime f1 encPairState (encList encUnary) →
      ComputableInPolyTime f2 encPairState (encList encUnary) →
      ComputableInPolyTime f3 encPairState (encList encUnary) →
      ComputableInPolyTime f7 encPairState (encList encUnary) →
      ComputableInPolyTime fx encPairState encUnary →
      ComputableInPolyTime fy encPairState encUnary →
      ComputableInPolyTime
        (fun st : PairState => (((f1 st, f2 st), (f3 st, f7 st)),
          st.2 ++ [(fx st, p), (fy st, q)]))
        encPairState encPairState := fun p q hf1 hf2 hf3 hf7 hfx hfy =>
    ((hf1.prod hf2).prod (hf3.prod hf7)).prod
      (listAppend' hacc
        (cons' (hfx.prod (const p))
          (cons' (hfy.prod (const q))
            (const ([] : List (ℕ × PermCode))))))
  unfold pairStep
  exact ite (bool_and' (unary_le' hl2 hl1) (unary_le' hl3 hl1))
    (ite (unary_le' (const 1) hl1)
      (ite (unary_le' hl3 hl2)
        (ite (unary_le' (const 1) hl2)
          (mkSt ((1, 2), 0) ((0, 1), 2) hd1 hd2 hr3 hr7 hh2 hh1)
          (ite (unary_le' (const 1) hl7)
            (mkSt ((0, 1), 2) ((0, 1), 2) hd1 hnil hr3 hd7 hh1 hh7)
            id'))
        (ite (unary_le' (const 1) hl3)
          (mkSt ((2, 0), 1) ((1, 2), 0) hd1 hr2 hd3 hr7 hh1 hh3)
          id'))
      (ite (unary_le' (const 2) hl7)
        (mkSt ((0, 1), 2) ((0, 1), 2) hnil hnil hnil hd7_2 hg70 hg71)
        id'))
    (ite (bool_and' (unary_le' hl1 hl2) (unary_le' hl3 hl2))
      (ite (unary_le' (const 1) hl2)
        (ite (unary_le' hl3 hl1)
          (ite (unary_le' (const 1) hl1)
            (mkSt ((1, 2), 0) ((0, 1), 2) hd1 hd2 hr3 hr7 hh2 hh1)
            (ite (unary_le' (const 1) hl7)
              (mkSt ((0, 1), 2) ((0, 1), 2) hnil hd2 hr3 hd7 hh2 hh7)
              id'))
          (ite (unary_le' (const 1) hl3)
            (mkSt ((1, 0), 2) ((2, 1), 0) hr1 hd2 hd3 hr7 hh2 hh3)
            id'))
        id')
      (ite (unary_le' (const 1) hl3)
        (ite (unary_le' hl2 hl1)
          (ite (unary_le' (const 1) hl1)
            (mkSt ((2, 0), 1) ((1, 2), 0) hd1 hr2 hd3 hr7 hh1 hh3)
            (ite (unary_le' (const 1) hl7)
              (mkSt ((0, 1), 2) ((0, 1), 2) hnil hr2 hd3 hd7 hh3 hh7)
              id'))
          (ite (unary_le' (const 1) hl2)
            (mkSt ((1, 0), 2) ((2, 1), 0) hr1 hd2 hd3 hr7 hh2 hh3)
            id'))
        id'))

/-- Exact equivalence between iterating `pairStep` and `pairRemaining`. -/
private lemma pairStep_iterate_eq :
    ∀ (t : ℕ) (r1 r2 r3 r7 : List ℕ) (acc : List (ℕ × PermCode)),
      r1.length + r2.length + r3.length + r7.length ≤ 2 * t + 1 →
      (pairStep^[t] (((r1, r2), (r3, r7)), acc)).2 =
        acc ++ (pairRemaining r1 r2 r3 r7).flatMap encodeRemPairList := by
  have hnoop : ∀ (r1 r2 r3 r7 : List ℕ) (acc : List (ℕ × PermCode)),
      pairStep (((r1, r2), (r3, r7)), acc) = (((r1, r2), (r3, r7)), acc) →
      ∀ s : ℕ, pairStep^[s] (((r1, r2), (r3, r7)), acc) = (((r1, r2), (r3, r7)), acc) := by
    intro r1 r2 r3 r7 acc hfix s
    induction s with
    | zero => rfl
    | succ s ih => rw [Function.iterate_succ_apply', ih, hfix]
  intro t
  induction t with
  | zero =>
    intro r1 r2 r3 r7 acc hlen
    rw [Function.iterate_zero_apply]
    by_cases hc1 : r2.length ≤ r1.length ∧ r3.length ≤ r1.length
    · rw [pairRemaining_of_max1 hc1]
      rcases r1 with _ | ⟨a, r1'⟩
      · rcases r7 with _ | ⟨d₁, _ | ⟨d₂, r7'⟩⟩
        · simp
        · simp
        · simp only [List.length_nil, List.length_cons] at hlen; omega
      · have hr10 : r1' = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
        have hr20 : r2 = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
        have hr30 : r3 = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
        have hr70 : r7 = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
        subst hr10; subst hr20; subst hr30; subst hr70; simp
    · by_cases hc2 : r1.length ≤ r2.length ∧ r3.length ≤ r2.length
      · rw [pairRemaining_of_max2 hc1 hc2]
        rcases r2 with _ | ⟨b, r2'⟩
        · simp
        · have hr10 : r1 = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
          have hr30 : r3 = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
          have hr70 : r7 = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
          subst hr10; subst hr30; subst hr70; simp
      · rw [pairRemaining_of_max3 hc1 hc2]
        rcases r3 with _ | ⟨c, r3'⟩
        · simp
        · have hr10 : r1 = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
          have hr20 : r2 = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
          have hr70 : r7 = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
          subst hr10; subst hr20; subst hr70; simp
  | succ t ih =>
    intro r1 r2 r3 r7 acc hlen
    rw [Function.iterate_succ_apply]
    by_cases hc1 : r2.length ≤ r1.length ∧ r3.length ≤ r1.length
    · rw [pairRemaining_of_max1 hc1]
      rcases r1 with _ | ⟨a, r1'⟩
      · have hr20 : r2 = [] := List.eq_nil_of_length_eq_zero (by simpa using hc1.1)
        have hr30 : r3 = [] := List.eq_nil_of_length_eq_zero (by simpa using hc1.2)
        subst hr20; subst hr30
        rcases r7 with _ | ⟨d₁, _ | ⟨d₂, r7'⟩⟩
        · have hfix : pairStep ((([], []), ([], [])), acc) = ((([], []), ([], [])), acc) := by
            unfold pairStep; simp
          rw [hfix, hnoop _ _ _ _ _ hfix t]; simp
        · have hfix : pairStep ((([], []), ([], [d₁])), acc) = ((([], []), ([], [d₁])), acc) := by
            unfold pairStep; simp
          rw [hfix, hnoop _ _ _ _ _ hfix t]; simp
        · have hps : pairStep ((([], []), ([], d₁ :: d₂ :: r7')), acc) =
              ((([], []), ([], r7')), acc ++ [(d₁, ((0, 1), 2)), (d₂, ((0, 1), 2))]) := by
            unfold pairStep; simp
          rw [hps, ih [] [] [] r7' _ (by simp at hlen ⊢; omega)]
          simp [encodeRemPairList, List.append_assoc]
      · by_cases h32 : r3.length ≤ r2.length
        · rcases r2 with _ | ⟨b, r2'⟩
          · have hr30 : r3 = [] := List.eq_nil_of_length_eq_zero (by simpa using h32)
            subst hr30
            rcases r7 with _ | ⟨d, r7'⟩
            · have hfix : pairStep (((a :: r1', []), ([], [])), acc) =
                  (((a :: r1', []), ([], [])), acc) := by unfold pairStep; simp
              rw [hfix, hnoop _ _ _ _ _ hfix t]; simp
            · have hps : pairStep (((a :: r1', []), ([], d :: r7')), acc) =
                  (((r1', []), ([], r7')), acc ++ [(a, ((0, 1), 2)), (d, ((0, 1), 2))]) := by
                unfold pairStep; simp
              rw [hps, ih _ _ _ _ _ (by simp at hlen ⊢; omega)]
              simp [encodeRemPairList, List.append_assoc]
          · have hps : pairStep (((a :: r1', b :: r2'), (r3, r7)), acc) =
                (((r1', r2'), (r3, r7)), acc ++ [(b, ((1, 2), 0)), (a, ((0, 1), 2))]) := by
              simp only [List.length_cons] at hc1 h32
              unfold pairStep; simp [hc1.1, hc1.2, h32]
            rw [hps, ih _ _ _ _ _ (by simp at hlen ⊢; omega)]
            simp only [List.length_cons] at h32 ⊢
            simp [h32, encodeRemPairList, List.append_assoc]
        · rcases r3 with _ | ⟨c, r3'⟩
          · simp at h32
          · have hps : pairStep (((a :: r1', r2), (c :: r3', r7)), acc) =
                (((r1', r2), (r3', r7)), acc ++ [(a, ((2, 0), 1)), (c, ((1, 2), 0))]) := by
              simp only [List.length_cons] at hc1 h32
              unfold pairStep; simp [hc1.1, hc1.2, h32]
            rw [hps, ih _ _ _ _ _ (by simp at hlen ⊢; omega)]
            simp only [List.length_cons] at h32 ⊢
            simp [h32, encodeRemPairList, List.append_assoc]
    · by_cases hc2 : r1.length ≤ r2.length ∧ r3.length ≤ r2.length
      · rw [pairRemaining_of_max2 hc1 hc2]
        rcases r2 with _ | ⟨b, r2'⟩
        · exfalso; simp only [List.length_nil, Nat.le_zero] at hc2
          exact hc1 ⟨by simp [hc2.1], by simp [hc2.2]⟩
        · by_cases h31 : r3.length ≤ r1.length
          · rcases r1 with _ | ⟨a, r1'⟩
            · have hr30 : r3 = [] := List.eq_nil_of_length_eq_zero (by simpa using h31)
              subst hr30
              rcases r7 with _ | ⟨d, r7'⟩
              · have hfix : pairStep ((([], b :: r2'), ([], [])), acc) =
                    ((([], b :: r2'), ([], [])), acc) := by unfold pairStep; simp
                rw [hfix, hnoop _ _ _ _ _ hfix t]; simp
              · have hps : pairStep ((([], b :: r2'), ([], d :: r7')), acc) =
                    ((([], r2'), ([], r7')), acc ++ [(b, ((0, 1), 2)), (d, ((0, 1), 2))]) := by
                  unfold pairStep; simp
                rw [hps, ih _ _ _ _ _ (by simp at hlen ⊢; omega)]
                simp [encodeRemPairList, List.append_assoc]
            · have hps : pairStep (((a :: r1', b :: r2'), (r3, r7)), acc) =
                  (((r1', r2'), (r3, r7)), acc ++ [(b, ((1, 2), 0)), (a, ((0, 1), 2))]) := by
                have hn21 : ¬ (r2'.length + 1 ≤ r1'.length + 1) := by
                  simp only [List.length_cons] at hc1 h31; omega
                unfold pairStep
                simp only [List.length_cons, Bool.and_eq_true, decide_eq_true_eq] at hc2 h31 ⊢
                simp [hn21, hc2.1, hc2.2, h31]
              rw [hps, ih _ _ _ _ _ (by simp at hlen ⊢; omega)]
              simp only [List.length_cons] at h31 ⊢
              simp [h31, encodeRemPairList, List.append_assoc]
          · rcases r3 with _ | ⟨c, r3'⟩
            · simp at h31
            · have hps : pairStep (((r1, b :: r2'), (c :: r3', r7)), acc) =
                  (((r1, r2'), (r3', r7)), acc ++ [(b, ((1, 0), 2)), (c, ((2, 1), 0))]) := by
                have hn31 : ¬ (r3'.length + 1 ≤ r1.length) := by
                  simpa only [List.length_cons] using h31
                unfold pairStep
                simp only [List.length_cons, Bool.and_eq_true, decide_eq_true_eq] at hc2 ⊢
                simp [hn31, hc2.1, hc2.2]
              rw [hps, ih _ _ _ _ _ (by simp at hlen ⊢; omega)]
              simp only [List.length_cons] at h31 ⊢
              simp [h31, encodeRemPairList, List.append_assoc]
      · rw [pairRemaining_of_max3 hc1 hc2]
        rcases r3 with _ | ⟨c, r3'⟩
        · exfalso; simp only [List.length_nil, Nat.zero_le, and_true] at hc1 hc2; omega
        · have hn31 : ¬ (r3'.length + 1 ≤ r1.length) := by
            simp only [List.length_cons] at hc1 hc2; omega
          have hn32 : ¬ (r3'.length + 1 ≤ r2.length) := by
            simp only [List.length_cons] at hc1 hc2; omega
          by_cases h21 : r2.length ≤ r1.length
          · rcases r1 with _ | ⟨a, r1'⟩
            · have hr20 : r2 = [] := List.eq_nil_of_length_eq_zero (by simpa using h21)
              subst hr20
              rcases r7 with _ | ⟨d, r7'⟩
              · have hfix : pairStep ((([], []), (c :: r3', [])), acc) =
                    ((([], []), (c :: r3', [])), acc) := by unfold pairStep; simp
                rw [hfix, hnoop _ _ _ _ _ hfix t]; simp
              · have hps : pairStep ((([], []), (c :: r3', d :: r7')), acc) =
                    ((([], []), (r3', r7')), acc ++ [(c, ((0, 1), 2)), (d, ((0, 1), 2))]) := by
                  unfold pairStep; simp
                rw [hps, ih _ _ _ _ _ (by simp at hlen ⊢; omega)]
                simp [encodeRemPairList, List.append_assoc]
            · have hps : pairStep (((a :: r1', r2), (c :: r3', r7)), acc) =
                  (((r1', r2), (r3', r7)), acc ++ [(a, ((2, 0), 1)), (c, ((1, 2), 0))]) := by
                have hn31' : ¬ (r3'.length + 1 ≤ r1'.length + 1) := by
                  simpa only [List.length_cons] using hn31
                unfold pairStep
                simp only [List.length_cons, Bool.and_eq_true, decide_eq_true_eq] at h21 ⊢
                simp [hn31', hn32, h21]
              rw [hps, ih _ _ _ _ _ (by simp at hlen ⊢; omega)]
              simp only [List.length_cons] at h21 ⊢
              simp [h21, encodeRemPairList, List.append_assoc]
          · rcases r2 with _ | ⟨b, r2'⟩
            · simp at h21
            · have hps : pairStep (((r1, b :: r2'), (c :: r3', r7)), acc) =
                  (((r1, r2'), (r3', r7)), acc ++ [(b, ((1, 0), 2)), (c, ((2, 1), 0))]) := by
                have hn32' : ¬ (r3'.length + 1 ≤ r2'.length + 1) := by
                  simpa only [List.length_cons] using hn32
                unfold pairStep
                simp only [List.length_cons, Bool.and_eq_true, decide_eq_true_eq] at h21 ⊢
                simp [hn31, hn32', h21]
              rw [hps, ih _ _ _ _ _ (by simp at hlen ⊢; omega)]
              simp only [List.length_cons] at h21 ⊢
              simp [h21, encodeRemPairList, List.append_assoc]

/-- Numeric tag `1..7` for `classifyTriple (a, b, c)` over `ℚ`. -/
private def classifyCode (a b c : ℚ) : ℕ :=
  if b < a then
    if a < c then 1
    else if c < b then 3
    else 4
  else if a < c then
    if c < b then 2
    else 5
  else if c < b then 6
  else 7

private def regionTag : ColRegion → ℕ
  | .q1 => 1 | .q2 => 2 | .q3 => 3 | .q4 => 4 | .q5 => 5 | .q6 => 6 | .q7 => 7

private lemma classifyCode_eq_iff (a b c : ℚ) (r : ColRegion) :
    (classifyCode a b c == regionTag r) = decide (classifyTriple a b c = r) := by
  unfold classifyCode
  change _ = decide ((if b < a then if a < c then ColRegion.q1 else if c < b then .q3 else .q4
    else if a < c then if c < b then .q2 else .q5 else if c < b then .q6 else .q7) = r)
  by_cases h1 : b < a <;> by_cases h2 : a < c <;> by_cases h3 : c < b <;>
    (simp only [h1, h2, h3, ↓reduceIte]; cases r <;> rfl)

/-- Encoded column-permutation assignments for a `3 × m` rational matrix `(w0, w1, w2)`. -/
private def cyclicAssignsCode (m : ℕ) (w0 w1 w2 : List ℚ) : List (ℕ × PermCode) :=
  let reg (j : ℕ) : ℕ := classifyCode (w0.getD j 0) (w1.getD j 0) (w2.getD j 0)
  let js := List.range m
  let l1 := js.filter fun j => reg j == 1
  let l2 := js.filter fun j => reg j == 2
  let l3 := js.filter fun j => reg j == 3
  let l4 := js.filter fun j => reg j == 4
  let l5 := js.filter fun j => reg j == 5
  let l6 := js.filter fun j => reg j == 6
  let l7 := js.filter fun j => reg j == 7
  let base : List (ℕ × PermCode) :=
    [(l1.headD 0, ((0, 2), 1)), (l2.headD 0, ((1, 0), 2)), (l3.headD 0, ((2, 1), 0))]
  let p16 := ((l1.drop 1 |>.take l6.length).zip l6).flatMap fun q =>
    [(q.1, ((2, 1), 0)), (q.2, ((1, 0), 2))]
  let p24 := ((l2.drop 1 |>.take l4.length).zip l4).flatMap fun q =>
    [(q.1, ((1, 0), 2)), (q.2, ((0, 2), 1))]
  let p35 := ((l3.drop 1 |>.take l5.length).zip l5).flatMap fun q =>
    [(q.1, ((0, 2), 1)), (q.2, ((2, 1), 0))]
  let r1 := (l1.drop 1).drop l6.length
  let r2 := (l2.drop 1).drop l4.length
  let r3 := (l3.drop 1).drop l5.length
  let prem := (pairStep^[m] (((r1, r2), (r3, l7)), [])).2
  base ++ p16 ++ p24 ++ p35 ++ prem

private lemma cyclicAssignsCode_map_decode (m : ℕ) (w0 w1 w2 : List ℚ) :
    (cyclicAssignsCode m w0 w1 w2).map (fun q => (q.1, decodePerm q.2)) =
      cyclicColorAssignments m
        (fun j (ag : Fin 3) =>
          (if ag.val == 0 then w0 else if ag.val == 1 then w1 else w2).getD j 0) := by
  let col : ℕ → Fin 3 → ℚ := fun j ag =>
    (if ag.val == 0 then w0 else if ag.val == 1 then w1 else w2).getD j 0
  have hcol0 : ∀ j, col j 0 = w0.getD j 0 := fun _ => rfl
  have hcol1 : ∀ j, col j 1 = w1.getD j 0 := fun _ => rfl
  have hcol2 : ∀ j, col j 2 = w2.getD j 0 := fun _ => rfl
  have hfilt : ∀ r : ColRegion,
      ((List.range m).filter fun j =>
        classifyCode (w0.getD j 0) (w1.getD j 0) (w2.getD j 0) == regionTag r) =
      ((List.range m).filter fun j =>
        decide (classifyTriple (col j 0) (col j 1) (col j 2) = r)) := fun r => by
    congr 1; funext j; exact classifyCode_eq_iff _ _ _ r
  unfold cyclicAssignsCode
  dsimp only
  change _ = _
  have hr_bound : ∀ (n1 n2 n3 : ℕ),
      ((((List.range m).filter fun j =>
          classifyCode (w0.getD j 0) (w1.getD j 0) (w2.getD j 0) == 1).drop 1).drop n1).length +
      ((((List.range m).filter fun j =>
          classifyCode (w0.getD j 0) (w1.getD j 0) (w2.getD j 0) == 2).drop 1).drop n2).length +
      ((((List.range m).filter fun j =>
          classifyCode (w0.getD j 0) (w1.getD j 0) (w2.getD j 0) == 3).drop 1).drop n3).length +
      (((List.range m).filter fun j =>
          classifyCode (w0.getD j 0) (w1.getD j 0) (w2.getD j 0) == 7)).length ≤ 2 * m + 1 := by
    intro n1 n2 n3
    simp only [List.length_drop]
    have haux : ∀ l : List ℕ,
        (l.filter fun j => classifyCode (w0.getD j 0) (w1.getD j 0) (w2.getD j 0) == 1).length +
        (l.filter fun j => classifyCode (w0.getD j 0) (w1.getD j 0) (w2.getD j 0) == 2).length +
        (l.filter fun j => classifyCode (w0.getD j 0) (w1.getD j 0) (w2.getD j 0) == 3).length +
        (l.filter fun j => classifyCode (w0.getD j 0) (w1.getD j 0) (w2.getD j 0) == 7).length ≤
          l.length := by
      intro l; induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.filter_cons, List.length_cons]
        let step (tag : ℕ) : ℕ :=
          if classifyCode (w0.getD a 0) (w1.getD a 0) (w2.getD a 0) == tag then 1 else 0
        have hstep : step 1 + step 2 + step 3 + step 7 ≤ 1 := by
          dsimp [step]
          cases hv : classifyCode (w0.getD a 0) (w1.getD a 0) (w2.getD a 0) with
          | zero => simp
          | succ n =>
            rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp
        have hfl_len : ∀ tag : ℕ,
            ((a :: l).filter fun j =>
              classifyCode (w0.getD j 0) (w1.getD j 0) (w2.getD j 0) == tag).length =
            (l.filter fun j =>
              classifyCode (w0.getD j 0) (w1.getD j 0) (w2.getD j 0) == tag).length + step tag :=
          fun tag => by dsimp [step]; rw [List.filter_cons]; split_ifs <;> simp
        have e1 := hfl_len 1; have e2 := hfl_len 2; have e3 := hfl_len 3; have e7 := hfl_len 7
        simp only [List.filter_cons] at e1 e2 e3 e7
        omega
    have hsum4 := haux (List.range m)
    rw [List.length_range] at hsum4
    omega
  rw [pairStep_iterate_eq m _ _ _ _ [] (hr_bound _ _ _), List.nil_append]
  have hf1 := hfilt .q1; have hf2 := hfilt .q2; have hf3 := hfilt .q3
  have hf4 := hfilt .q4; have hf5 := hfilt .q5; have hf6 := hfilt .q6
  have hf7 := hfilt .q7
  dsimp only [regionTag] at hf1 hf2 hf3 hf4 hf5 hf6 hf7
  rw [hf1, hf2, hf3, hf4, hf5, hf6, hf7]
  simp only [List.drop_one, List.map_append, List.map_flatMap, List.map_cons, List.map_nil,
    map_decode_encodeRemPairList]
  rfl

private def lookupPermCode (assigns : List (ℕ × PermCode)) (j : ℕ) : PermCode :=
  match assigns.find? (fun p => p.1 == j) with
  | some q => q.2
  | none => ((0, 1), 2)

private lemma decodePerm_lookupPermCode (assigns : List (ℕ × PermCode)) (j : ℕ) :
    decodePerm (lookupPermCode assigns j) =
      lookupPerm (assigns.map fun q => (q.1, decodePerm q.2)) j := by
  induction assigns with
  | nil => rfl
  | cons q tl ih =>
    unfold lookupPermCode
    change decodePerm (match (q :: tl).find? (fun p => p.1 == j) with
        | some r => r.2 | none => ((0, 1), 2)) =
      match ((q :: tl).map fun r => (r.1, decodePerm r.2)).find? (fun p => p.1 == j) with
        | some (_, π) => π | none => colPerm 0 1 2
    simp only [List.map_cons, List.find?_cons]
    cases (q.1 == j)
    · exact ih
    · rfl

private def buildCandidateList (m : ℕ) (w0 w1 w2 : List ℚ)
    (assigns : List (ℕ × PermCode)) (c : ℕ) : List ℚ :=
  (List.range m).map fun j =>
    let idx := permCodeAt (lookupPermCode assigns j) c
    (if idx == 0 then w0 else if idx == 1 then w1 else w2).getD j 0

private lemma buildCandidateList_eq (m : ℕ) (w0 w1 w2 : List ℚ) (c : Fin 3) :
    buildCandidateList m w0 w1 w2 (cyclicAssignsCode m w0 w1 w2) c.val =
      (List.range m).map (cyclicThreeCandidates m
        (fun j (ag : Fin 3) =>
          (if ag.val == 0 then w0 else if ag.val == 1 then w1 else w2).getD j 0) c) := by
  unfold buildCandidateList
  refine List.map_congr_left fun j _ => ?_
  have hidx : natToFin3 (permCodeAt (lookupPermCode (cyclicAssignsCode m w0 w1 w2) j) c.val) =
      lookupPerm (cyclicColorAssignments m
        (fun j (ag : Fin 3) =>
          (if ag.val == 0 then w0 else if ag.val == 1 then w1 else w2).getD j 0)) j c := by
    rw [natToFin3_permCodeAt, decodePerm_lookupPermCode, cyclicAssignsCode_map_decode]
  let colFn : ℕ → Fin 3 → ℚ := fun r (ag : Fin 3) =>
    (if ag.val == 0 then w0 else if ag.val == 1 then w1 else w2).getD r 0
  change _ = colFn j (lookupPerm (cyclicColorAssignments m colFn) j c)
  rw [← hidx]
  set u := permCodeAt (lookupPermCode (cyclicAssignsCode m w0 w1 w2) j) c.val
  rcases u with _ | _ | u <;> rfl

/-- Constructive odd-`m` (`m = 2k + 1`) solver on three rational demand lists. -/
private def solveThreeOddList (k : ℕ) (d0 d1 d2 : List ℚ) : List ℚ :=
  let m := 2 * k + 1
  let cov (xs ys : List ℚ) : Bool :=
    decide (k + 1 ≤ ((List.range m).filter fun j => decide (ys.getD j 0 ≤ xs.getD j 0)).length)
  if cov d0 d1 && cov d0 d2 then (List.range m).map fun j => d0.getD j 0
  else if cov d1 d0 && cov d1 d2 then (List.range m).map fun j => d1.getD j 0
  else if cov d2 d0 && cov d2 d1 then (List.range m).map fun j => d2.getD j 0
  else
    let w1 := if cov d0 d1 then d1 else d2
    let w2 := if cov d0 d1 then d2 else d1
    let assigns := cyclicAssignsCode m d0 w1 w2
    let c0 := buildCandidateList m d0 w1 w2 assigns 0
    let c1 := buildCandidateList m d0 w1 w2 assigns 1
    let c2 := buildCandidateList m d0 w1 w2 assigns 2
    if decide (c0.sum ≤ 1) then c0
    else if decide (c1.sum ≤ 1) then c1
    else c2

private lemma solveThreeOddList_eq (k : ℕ) (d0 d1 d2 : List ℚ) :
    solveThreeOddList k d0 d1 d2 =
      (List.range (2 * k + 1)).map (solveThreeOdd (K := ℚ) k
        (fun (ag : Fin 3) j =>
          (if ag.val == 0 then d0 else if ag.val == 1 then d1 else d2).getD j 0)) := by
  let d : Fin 3 → ℕ → ℚ := fun ag j =>
    (if ag.val == 0 then d0 else if ag.val == 1 then d1 else d2).getD j 0
  let m := 2 * k + 1
  let cov (xs ys : List ℚ) : Bool :=
    decide (k + 1 ≤ ((List.range m).filter fun j => decide (ys.getD j 0 ≤ xs.getD j 0)).length)
  unfold solveThreeOddList
  change (if (cov d0 d1 && cov d0 d2) = true then _
    else if (cov d1 d0 && cov d1 d2) = true then _
    else if (cov d2 d0 && cov d2 d1) = true then _
    else _) =
    (List.range m).map (if (cov d0 d1 && cov d0 d2) = true then d 0
      else if (cov d1 d0 && cov d1 d2) = true then d 1
      else if (cov d2 d0 && cov d2 d1) = true then d 2
      else _)
  by_cases h0 : (cov d0 d1 && cov d0 d2) = true
  · rw [ite_eq_left h0, ite_eq_left h0]; rfl
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : (cov d1 d0 && cov d1 d2) = true
    · rw [ite_eq_left h1, ite_eq_left h1]; rfl
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : (cov d2 d0 && cov d2 d1) = true
      · rw [ite_eq_left h2, ite_eq_left h2]; rfl
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h01 : cov d0 d1 = true
        · have hcol : (fun j (ag : Fin 3) => d (colPerm 0 1 2 ag) j) =
              (fun j (ag : Fin 3) =>
                (if ag.val == 0 then d0 else if ag.val == 1 then d1 else d2).getD j 0) := by
            funext j ag; fin_cases ag <;> rfl
          have hc0 := buildCandidateList_eq m d0 d1 d2 0
          have hc1 := buildCandidateList_eq m d0 d1 d2 1
          have hc2 := buildCandidateList_eq m d0 d1 d2 2
          have h01' : k + 1 ≤ ((List.range (2 * k + 1)).filter fun j =>
              decide (d1.getD j 0 ≤ d0.getD j 0)).length := of_decide_eq_true h01
          rw [← hcol] at hc0 hc1 hc2
          change buildCandidateList m d0 d1 d2 _ 2 = _ at hc2
          simp only [m, d, Fin.val_zero, Fin.val_one, Nat.reduceBEq, beq_self_eq_true,
            Bool.false_eq_true, ↓reduceIte, h01', decide_true] at hc0 hc1 hc2 ⊢
          rw [hc0, hc1, hc2]
          simp only [decide_eq_true_eq]
          split_ifs <;> rfl
        · have hcol : (fun j (ag : Fin 3) => d (colPerm 0 2 1 ag) j) =
              (fun j (ag : Fin 3) =>
                (if ag.val == 0 then d0 else if ag.val == 1 then d2 else d1).getD j 0) := by
            funext j ag; fin_cases ag <;> rfl
          have hc0 := buildCandidateList_eq m d0 d2 d1 0
          have hc1 := buildCandidateList_eq m d0 d2 d1 1
          have hc2 := buildCandidateList_eq m d0 d2 d1 2
          have h01' : ¬ (k + 1 ≤ ((List.range (2 * k + 1)).filter fun j =>
              decide (d1.getD j 0 ≤ d0.getD j 0)).length) := fun h => h01 (decide_eq_true h)
          rw [← hcol] at hc0 hc1 hc2
          change buildCandidateList m d0 d2 d1 _ 2 = _ at hc2
          simp only [m, d, Fin.val_zero, Fin.val_one, Nat.reduceBEq, beq_self_eq_true,
            Bool.false_eq_true, ↓reduceIte, h01', decide_false] at hc0 hc1 hc2 ⊢
          rw [hc0, hc1, hc2]
          simp only [decide_eq_true_eq]
          split_ifs <;> rfl

/-- Unary computation of `(m - 1) / 2` via counting `{t ∈ [0, m) | 2 * t + 3 ≤ m}`. -/
private def halfOddIndex (m : ℕ) : ℕ :=
  ((List.range m).filter fun t => decide (2 * t + 3 ≤ m)).length

private lemma halfOddIndex_eq (m : ℕ) (hm : 3 ≤ m) :
    2 * halfOddIndex m + 1 = m ∨ 2 * halfOddIndex m + 2 = m := by
  have hfilt : ((List.range m).filter fun t => decide (2 * t + 3 ≤ m)) =
      List.range ((m - 1) / 2) := by
    have haux : ∀ r : ℕ, ((m - 1) / 2) ≤ r →
        ((List.range r).filter fun t => decide (2 * t + 3 ≤ m)) = List.range ((m - 1) / 2) := by
      intro r hr
      induction r with
      | zero =>
        have h0 : (m - 1) / 2 = 0 := by omega
        simp [h0]
      | succ s ih =>
        by_cases hle : (m - 1) / 2 ≤ s
        · rw [List.range_succ, List.filter_append, ih hle]
          have hfalse : ¬ (2 * s + 3 ≤ m) := by omega
          simp [hfalse]
        · have heq : (m - 1) / 2 = s + 1 := by omega
          rw [heq, List.range_succ, List.filter_append]
          have hsub : ((List.range s).filter fun t => decide (2 * t + 3 ≤ m)) = List.range s :=
            List.filter_eq_self.mpr fun t ht => decide_eq_true (by
              have := List.mem_range.mp ht; omega)
          have htrue : 2 * s + 3 ≤ m := by omega
          simp [hsub, htrue]
    exact haux m (by omega)
  unfold halfOddIndex
  rw [hfilt, List.length_range]
  omega

/-- Constructive polynomial-time solver for rational budget-division instances with at most `3`
agents at threshold `τ = m / 2` (**Theorem 3**, `techreport.tex:704-705, 1496-1766`). -/
def solveThreeAgentsHalf (I : RatBudgetInstance) : List ℚ :=
  let m := I.numProjects
  if m == 0 then []
  else if decide (m ≤ 2) then (1 : ℚ) :: List.replicate (m - 1) 0
  else
    let k := halfOddIndex m
    let pad := List.replicate m (0 : ℚ)
    let d0 := if decide (1 ≤ I.demands.length) then I.demands.getD 0 [] else pad
    let d1 := if decide (2 ≤ I.demands.length) then I.demands.getD 1 [] else pad
    let d2 := if decide (3 ≤ I.demands.length) then I.demands.getD 2 [] else pad
    let xs := solveThreeOddList k d0 d1 d2
    if 2 * k + 1 == m then xs else xs ++ [0]

private abbrev OddInp : Type := ((ℕ × List ℚ) × List ℚ) × List ℚ

private def encOddInp : OddInp ↪ List Bool :=
  encPair (encPair (encPair encUnary (encList encRat)) (encList encRat)) (encList encRat)

private lemma computableInPolyTime_cyclicAssignsCode :
    ComputableInPolyTime
      (fun p : OddInp => cyclicAssignsCode p.1.1.1 p.1.1.2 p.1.2 p.2)
      encOddInp (encList (encPair encUnary encPermCode)) := by
  have hm : ComputableInPolyTime (fun p : OddInp => p.1.1.1) encOddInp encUnary :=
    (fst _ _).fst'.fst'
  have hreg_filter : ∀ tag : ℕ, ComputableInPolyTime
      (fun p : OddInp => (List.range p.1.1.1).filter fun j =>
        classifyCode (p.1.1.2.getD j 0) (p.1.2.getD j 0) (p.2.getD j 0) == tag)
      encOddInp (encList encUnary) := fun tag => by
    refine filterWithInput (range.comp hm) ?_
    let encJ := encPair encOddInp encUnary
    have hj : ComputableInPolyTime (fun q : OddInp × ℕ => q.2) encJ encUnary := snd _ _
    have ha := listGetDWithInput ((fst encOddInp encUnary).fst'.fst'.snd') hj (0 : ℚ)
    have hb := listGetDWithInput ((fst encOddInp encUnary).fst'.snd') hj (0 : ℚ)
    have hc := listGetDWithInput ((fst encOddInp encUnary).snd') hj (0 : ℚ)
    have hcls : ComputableInPolyTime
        (fun q : OddInp × ℕ => classifyCode (q.1.1.1.2.getD q.2 0)
          (q.1.1.2.getD q.2 0) (q.1.2.getD q.2 0))
        encJ encUnary :=
      ite (rat_lt' hb ha)
        (ite (rat_lt' ha hc) (const 1) (ite (rat_lt' hc hb) (const 3) (const 4)))
        (ite (rat_lt' ha hc)
          (ite (rat_lt' hc hb) (const 2) (const 5))
          (ite (rat_lt' hc hb) (const 6) (const 7)))
    exact unary_beq hcls (const tag)
  have hl1 := hreg_filter 1
  have hl2 := hreg_filter 2
  have hl3 := hreg_filter 3
  have hl4 := hreg_filter 4
  have hl5 := hreg_filter 5
  have hl6 := hreg_filter 6
  have hl7 := hreg_filter 7
  have hnilA : ComputableInPolyTime (fun _ : OddInp => ([] : List (ℕ × PermCode)))
      encOddInp (encList (encPair encUnary encPermCode)) := const []
  have hbase :=
    cons' ((listHeadDWithInput hl1 (const 0)).prod (const (((0, 2), 1) : PermCode)))
      (cons' ((listHeadDWithInput hl2 (const 0)).prod (const (((1, 0), 2) : PermCode)))
        (cons' ((listHeadDWithInput hl3 (const 0)).prod (const (((2, 1), 0) : PermCode))) hnilA))
  have mkOuter : ∀ {fl fr : OddInp → List ℕ} (pa pb : PermCode),
      ComputableInPolyTime fl encOddInp (encList encUnary) →
      ComputableInPolyTime fr encOddInp (encList encUnary) →
      ComputableInPolyTime
        (fun p : OddInp => (((fl p).drop 1 |>.take (fr p).length).zip (fr p)).flatMap fun q =>
          [(q.1, pa), (q.2, pb)])
        encOddInp (encList (encPair encUnary encPermCode)) := fun pa pb hfl hfr => by
    have hz := (ComputableInPolyTime.zip encUnary encUnary).comp
      ((listTakeWithInput (listDropWithInput hfl (const 1))
        ((length_list encUnary).comp hfr)).prod hfr)
    refine flatMapWithInput hz ?_
    let encQ := encPair encOddInp (encPair encUnary encUnary)
    have hq1 : ComputableInPolyTime (fun s : OddInp × (ℕ × ℕ) => s.2.1) encQ encUnary :=
      (snd _ _).fst'
    have hq2 : ComputableInPolyTime (fun s : OddInp × (ℕ × ℕ) => s.2.2) encQ encUnary :=
      (snd _ _).snd'
    exact cons' (hq1.prod (const pa))
      (cons' (hq2.prod (const pb)) (const ([] : List (ℕ × PermCode))))
  have hp16 := mkOuter ((2, 1), 0) ((1, 0), 2) hl1 hl6
  have hp24 := mkOuter ((1, 0), 2) ((0, 2), 1) hl2 hl4
  have hp35 := mkOuter ((0, 2), 1) ((2, 1), 0) hl3 hl5
  have hr1 := listDropWithInput (listDropWithInput hl1 (const 1)) ((length_list encUnary).comp hl6)
  have hr2 := listDropWithInput (listDropWithInput hl2 (const 1)) ((length_list encUnary).comp hl4)
  have hr3 := listDropWithInput (listDropWithInput hl3 (const 1)) ((length_list encUnary).comp hl5)
  have hinit : ComputableInPolyTime
      (fun p : OddInp => (((_, _), (_, _)), ([] : List (ℕ × PermCode))))
      encOddInp encPairState :=
    ((hr1.prod hr2).prod (hr3.prod hl7)).prod hnilA
  have hprem := (iterate_of_bounded_growth hm hinit computableInPolyTime_pairStep
    pairStep_bounded_growth).snd'
  exact listAppend' (listAppend' (listAppend' (listAppend' hbase hp16) hp24) hp35) hprem

private lemma computableInPolyTime_buildCandidateList (c : ℕ) :
    ComputableInPolyTime
      (fun p : OddInp × List (ℕ × PermCode) =>
        buildCandidateList p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 c)
      (encPair encOddInp (encList (encPair encUnary encPermCode))) (encList encRat) := by
  let encP := encPair encOddInp (encList (encPair encUnary encPermCode))
  have hm : ComputableInPolyTime (fun p : OddInp × List (ℕ × PermCode) => p.1.1.1.1)
      encP encUnary := (fst _ _).fst'.fst'.fst'
  refine mapWithInput (range.comp hm) ?_
  let encJ := encPair encP encUnary
  have hj : ComputableInPolyTime (fun s : (OddInp × List (ℕ × PermCode)) × ℕ => s.2)
      encJ encUnary := snd _ _
  have hass : ComputableInPolyTime (fun s : (OddInp × List (ℕ × PermCode)) × ℕ => s.1.2)
      encJ (encList (encPair encUnary encPermCode)) := (fst _ _).snd'
  have hfind : ComputableInPolyTime
      (fun s : (OddInp × List (ℕ × PermCode)) × ℕ => s.1.2.find? fun p => p.1 == s.2)
      encJ (encOption (encPair encUnary encPermCode)) :=
    findWithInput hass
      (unary_beq ((snd encJ (encPair encUnary encPermCode)).fst')
        ((fst encJ (encPair encUnary encPermCode)).snd'))
  have hlkp : ComputableInPolyTime
      (fun s : (OddInp × List (ℕ × PermCode)) × ℕ => lookupPermCode s.1.2 s.2)
      encJ encPermCode := by
    refine (optionElimWithInput (body := fun _ (q : ℕ × PermCode) => q.2)
      hfind (const (((0, 1), 2) : PermCode))
      ((snd encJ (encPair encUnary encPermCode)).snd')).of_enc_eq fun s => ?_
    unfold lookupPermCode
    cases s.1.2.find? (fun p => p.1 == s.2) <;> rfl
  have hidx : ComputableInPolyTime
      (fun s : (OddInp × List (ℕ × PermCode)) × ℕ => permCodeAt (lookupPermCode s.1.2 s.2) c)
      encJ encUnary :=
    ite (unary_beq (const c) (const 0)) hlkp.fst'.fst'
      (ite (unary_beq (const c) (const 1)) hlkp.fst'.snd' hlkp.snd')
  have hw0 : ComputableInPolyTime (fun s : (OddInp × List (ℕ × PermCode)) × ℕ => s.1.1.1.1.2)
      encJ (encList encRat) := (fst _ _).fst'.fst'.fst'.snd'
  have hw1 : ComputableInPolyTime (fun s : (OddInp × List (ℕ × PermCode)) × ℕ => s.1.1.1.2)
      encJ (encList encRat) := (fst _ _).fst'.fst'.snd'
  have hw2 : ComputableInPolyTime (fun s : (OddInp × List (ℕ × PermCode)) × ℕ => s.1.1.2)
      encJ (encList encRat) := (fst _ _).fst'.snd'
  have hrow := ite (unary_beq hidx (const 0)) hw0 (ite (unary_beq hidx (const 1)) hw1 hw2)
  exact listGetDWithInput hrow hj (0 : ℚ)

private lemma computableInPolyTime_solveThreeOddList :
    ComputableInPolyTime
      (fun p : OddInp => solveThreeOddList p.1.1.1 p.1.1.2 p.1.2 p.2)
      encOddInp (encList encRat) := by
  have hk : ComputableInPolyTime (fun p : OddInp => p.1.1.1) encOddInp encUnary :=
    (fst _ _).fst'.fst'
  have hm := unary_add' (unary_mul' (const 2) hk) (const 1)
  have hd0 : ComputableInPolyTime (fun p : OddInp => p.1.1.2) encOddInp (encList encRat) :=
    (fst _ _).fst'.snd'
  have hd1 : ComputableInPolyTime (fun p : OddInp => p.1.2) encOddInp (encList encRat) :=
    (fst _ _).snd'
  have hd2 : ComputableInPolyTime (fun p : OddInp => p.2) encOddInp (encList encRat) := snd _ _
  have hcov : ∀ (fx fy : OddInp → List ℚ),
      ComputableInPolyTime fx encOddInp (encList encRat) →
      ComputableInPolyTime fy encOddInp (encList encRat) →
      ComputableInPolyTime
        (fun p : OddInp => decide (p.1.1.1 + 1 ≤
          ((List.range (2 * p.1.1.1 + 1)).filter fun j =>
            decide ((fy p).getD j 0 ≤ (fx p).getD j 0)).length))
        encOddInp encBool := fun fx fy hfx hfy => by
    have hfl := filterWithInput
      (test := fun (p : OddInp) (j : ℕ) => decide ((fy p).getD j 0 ≤ (fx p).getD j 0))
      (range.comp hm)
      (rat_le'
        (listGetDWithInput (hfy.comp (fst encOddInp encUnary)) (snd encOddInp encUnary) (0 : ℚ))
        (listGetDWithInput (hfx.comp (fst encOddInp encUnary)) (snd encOddInp encUnary) (0 : ℚ)))
    exact unary_le' (unary_add' hk (const 1)) ((length_list encUnary).comp hfl)
  have htakeRow : ∀ (fx : OddInp → List ℚ),
      ComputableInPolyTime fx encOddInp (encList encRat) →
      ComputableInPolyTime
        (fun p : OddInp => (List.range (2 * p.1.1.1 + 1)).map fun j => (fx p).getD j 0)
        encOddInp (encList encRat) := fun fx hfx =>
    mapWithInput (f := fun (p : OddInp) (j : ℕ) => (fx p).getD j 0) (range.comp hm)
      (listGetDWithInput (hfx.comp (fst encOddInp encUnary)) (snd encOddInp encUnary) (0 : ℚ))
  have hw1 := ite (hcov _ _ hd0 hd1) hd1 hd2
  have hw2 := ite (hcov _ _ hd0 hd1) hd2 hd1
  have hsub : ComputableInPolyTime
      (fun p : OddInp => (((2 * p.1.1.1 + 1, p.1.1.2),
        if decide (p.1.1.1 + 1 ≤ ((List.range (2 * p.1.1.1 + 1)).filter fun j =>
            decide (p.1.2.getD j 0 ≤ p.1.1.2.getD j 0)).length) then p.1.2 else p.2),
        if decide (p.1.1.1 + 1 ≤ ((List.range (2 * p.1.1.1 + 1)).filter fun j =>
            decide (p.1.2.getD j 0 ≤ p.1.1.2.getD j 0)).length) then p.2 else p.1.2))
      encOddInp encOddInp := ((hm.prod hd0).prod hw1).prod hw2
  have hass := computableInPolyTime_cyclicAssignsCode.comp hsub
  have hpair := hsub.prod hass
  have hc0 := (computableInPolyTime_buildCandidateList 0).comp hpair
  have hc1 := (computableInPolyTime_buildCandidateList 1).comp hpair
  have hc2 := (computableInPolyTime_buildCandidateList 2).comp hpair
  exact ite (bool_and' (hcov _ _ hd0 hd1) (hcov _ _ hd0 hd2)) (htakeRow _ hd0)
    (ite (bool_and' (hcov _ _ hd1 hd0) (hcov _ _ hd1 hd2)) (htakeRow _ hd1)
      (ite (bool_and' (hcov _ _ hd2 hd0) (hcov _ _ hd2 hd1)) (htakeRow _ hd2)
        (ite (rat_le' (computableInPolyTime_rat_listSum' hc0) (const (1 : ℚ))) hc0
          (ite (rat_le' (computableInPolyTime_rat_listSum' hc1) (const (1 : ℚ))) hc1 hc2))))

/-- **Theorem 3 (polynomial-time certificate)** (`\label{thm3}`,
`techreport.tex:704-705, 1496-1766`): `solveThreeAgentsHalf` is computable in polynomial time on a
multi-tape Turing machine under the standard binary encoding `encRatBudgetInstance`. -/
theorem computableInPolyTime_solveThreeAgentsHalf :
    ComputableInPolyTime solveThreeAgentsHalf encRatBudgetInstance (encList encRat) := by
  have hm := (encRatBudgetInstance_numProjects_polyTime id')
  have hdem := (encRatBudgetInstance_demands_polyTime id')
  have hn := (length_list (encList encRat)).comp hdem
  have hk : ComputableInPolyTime (fun I : RatBudgetInstance => halfOddIndex I.numProjects)
      encRatBudgetInstance encUnary := by
    refine (length_list encUnary).comp (filterWithInput
      (test := fun (I : RatBudgetInstance) (t : ℕ) => decide (2 * t + 3 ≤ I.numProjects))
      (range.comp hm)
      (unary_le'
        (unary_add' (unary_mul' (const 2) (snd encRatBudgetInstance encUnary)) (const 3))
        (hm.comp (fst encRatBudgetInstance encUnary))))
  have hpad := replicate (encA := encRat) hm (const (0 : ℚ))
  have hd0 := ite (unary_le' (const 1) hn) (listGetDWithInput hdem (const 0) []) hpad
  have hd1 := ite (unary_le' (const 2) hn) (listGetDWithInput hdem (const 1) []) hpad
  have hd2 := ite (unary_le' (const 3) hn) (listGetDWithInput hdem (const 2) []) hpad
  have hxs := computableInPolyTime_solveThreeOddList.comp (((hk.prod hd0).prod hd1).prod hd2)
  exact ite (unary_beq hm (const 0)) (const ([] : List ℚ))
    (ite (unary_le' hm (const 2))
      (cons' (const (1 : ℚ))
        (replicate (encA := encRat) (unary_sub' hm (const 1)) (const (0 : ℚ))))
      (ite (unary_beq (unary_add' (unary_mul' (const 2) hk) (const 1)) hm)
        hxs
        (listAppend' hxs (cons' (const (0 : ℚ)) (const ([] : List ℚ))))))

/-- **Theorem 3 (algorithmic correctness)** (`\label{thm3}`, `techreport.tex:704-705, 1496-1766`):
for every valid rational instance `I` with at most `3` agents (in particular `I.numAgents = 3`),
`solveThreeAgentsHalf I` outputs a length-`m` rational vector whose real allocation is
budget-feasible and satisfies all agents at threshold `τ = m / 2`. -/
theorem solveThreeAgentsHalf_spec {I : RatBudgetInstance} (h : I.IsValid)
    (hn : I.numAgents ≤ 3) :
    (solveThreeAgentsHalf I).length = I.numProjects ∧
    IsBudgetFeasible (RatBudgetInstance.listToRealAlloc I.numProjects (solveThreeAgentsHalf I)) ∧
    (I.toRealInstance h).SatisfiesAll ((I.numProjects : ℝ) / 2)
      (RatBudgetInstance.listToRealAlloc I.numProjects (solveThreeAgentsHalf I)) := by
  classical
  set m := I.numProjects with hm_def
  by_cases hm0 : m = 0
  · have hxs : solveThreeAgentsHalf I = [] := by simp [solveThreeAgentsHalf, ← hm_def, hm0]
    have hm0' : I.numProjects = 0 := hm_def.symm.trans hm0
    rw [hxs]
    refine ⟨hm0'.symm, ⟨fun j => (hm0' ▸ j).elim0, ?_⟩, fun i => ?_⟩
    · rw [totalBudget_eq_sum]
      have hempty : (Finset.univ : Finset (Fin I.numProjects)) = ∅ :=
        Finset.univ_eq_empty_iff.mpr ⟨fun j => (hm0' ▸ j).elim0⟩
      rw [hempty, Finset.sum_empty]; norm_num
    · have htau0 : ((I.numProjects : ℝ) / 2) = 0 := by simp [hm0']
      rw [BudgetDivisionInstance.satisfies_iff_covers, htau0, covers_iff]; simp
  · by_cases hm2 : m ≤ 2
    · have hxs : solveThreeAgentsHalf I = (1 : ℚ) :: List.replicate (m - 1) 0 := by
        simp [solveThreeAgentsHalf, ← hm_def, hm0, hm2]
      rw [hxs]
      have hlen : ((1 : ℚ) :: List.replicate (m - 1) 0).length = m := by simp; omega
      let x := RatBudgetInstance.listToRealAlloc m ((1 : ℚ) :: List.replicate (m - 1) 0)
      have hxa : IsAllocation x := fun j => by
        rcases j with ⟨_ | t, ht⟩
        · simp [x, RatBudgetInstance.listToRealAlloc_getD, List.getD_eq_getElem?_getD]
        · simp only [x, RatBudgetInstance.listToRealAlloc_getD, List.getD_eq_getElem?_getD,
            List.getElem?_cons_succ, List.getElem?_replicate]
          split_ifs <;> simp
      have hxb : totalBudget x ≤ 1 := by
        rw [RatBudgetInstance.totalBudget_listToRealAlloc hlen]; simp
      have hxb_eq : totalBudget x = 1 := by
        rw [RatBudgetInstance.totalBudget_listToRealAlloc hlen]; simp
      have hsat1 := satisfiesAll_one_of_totalBudget_eq_one (I.toRealInstance h) hxb_eq
      refine ⟨hlen, ⟨hxa, hxb⟩, fun i => ?_⟩
      exact covers_iff.mpr ((by
        have hmr : (I.numProjects : ℝ) ≤ 2 := by exact_mod_cast hm2
        linarith : (I.numProjects : ℝ) / 2 ≤ 1).trans (covers_iff.mp (hsat1 i)))
    · have hm3 : 3 ≤ m := by omega
      set k := halfOddIndex m
      have hk_cases := halfOddIndex_eq m hm3
      have hk1 : 1 ≤ k := by omega
      let pad := List.replicate m (0 : ℚ)
      let rowOf (t : ℕ) : List ℚ :=
        if decide (t + 1 ≤ I.demands.length) then I.demands.getD t [] else pad
      have hrow_valid : ∀ t : ℕ, (rowOf t).length = m ∧ (∀ q ∈ rowOf t, 0 ≤ q) ∧
          (rowOf t).sum ≤ 1 := by
        intro t
        dsimp [rowOf]
        by_cases ht : t + 1 ≤ I.demands.length
        · rw [ite_eq_left (decide_eq_true ht)]
          have hlt_t : t < I.demands.length := by omega
          have hget : I.demands.getD t [] = I.demands[t] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_t]
          rw [hget]
          exact h I.demands[t] (List.getElem_mem hlt_t)
        · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨List.length_replicate, fun q hq => ?_, by simp [pad]⟩
          rw [List.eq_of_mem_replicate hq]
      let d : Fin 3 → ℕ → ℚ := fun ag j =>
        (if ag.val == 0 then rowOf 0 else if ag.val == 1 then rowOf 1 else rowOf 2).getD j 0
      have hd_row : ∀ (ag : Fin 3) (j : ℕ), d ag j = (rowOf ag.val).getD j 0 := by
        intro ag j; fin_cases ag <;> rfl
      have hd_nn : ∀ ag : Fin 3, ∀ j < 2 * k + 1, 0 ≤ d ag j := by
        intro ag j hj
        rw [hd_row]
        obtain ⟨hl, hnn, _⟩ := hrow_valid ag.val
        have hjl : j < (rowOf ag.val).length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
        exact hnn _ (List.getElem_mem hjl)
      have hd_sum : ∀ ag : Fin 3, ((List.range (2 * k + 1)).map (d ag)).sum ≤ 1 := by
        intro ag
        obtain ⟨hl, hnn, hsm⟩ := hrow_valid ag.val
        have htake : ((List.range (2 * k + 1)).map (d ag)) = (rowOf ag.val).take (2 * k + 1) := by
          refine List.ext_getElem (by simp [hl]; omega) fun j hj1 hj2 => ?_
          simp only [List.getElem_map, List.getElem_range, hd_row, List.getElem_take,
            List.getD_eq_getElem?_getD]
          have hjl : j < (rowOf ag.val).length := by simp at hj1; omega
          simp [List.getElem?_eq_getElem hjl]
        rw [htake]
        have hsplit : ((rowOf ag.val).take (2 * k + 1)).sum +
            ((rowOf ag.val).drop (2 * k + 1)).sum = (rowOf ag.val).sum := by
          rw [← List.sum_append, List.take_append_drop]
        have hdrop_nn : 0 ≤ ((rowOf ag.val).drop (2 * k + 1)).sum :=
          List.sum_nonneg fun q hq => hnn q (List.mem_of_mem_drop hq)
        linarith
      obtain ⟨hx_nn, hx_sum, hx_cov⟩ := solveThreeOdd_spec k hk1 d hd_nn hd_sum
      set xs := solveThreeOddList k (rowOf 0) (rowOf 1) (rowOf 2)
      have hxs_eq : xs = (List.range (2 * k + 1)).map (solveThreeOdd k d) :=
        solveThreeOddList_eq k (rowOf 0) (rowOf 1) (rowOf 2)
      have hxs_len : xs.length = 2 * k + 1 := by simp [hxs_eq]
      have hxs_get : ∀ j < 2 * k + 1, xs.getD j 0 = solveThreeOdd k d j := by
        intro j hj
        rw [hxs_eq]
        simp [List.getD_eq_getElem?_getD, hj]
      have hdem_ag : ∀ (i : Fin I.numAgents) (j : Fin m),
          (I.toRealInstance h).demand i j = ((d ⟨i.val, by omega⟩ j.val : ℚ) : ℝ) := by
        intro i j
        rw [RatBudgetInstance.toRealInstance_demand, RatBudgetInstance.demandAt_eq_row_getD i.isLt,
          hd_row]
        dsimp only [rowOf]
        have hi1 : i.val + 1 ≤ I.demands.length := i.isLt
        rw [ite_eq_left (decide_eq_true hi1)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
      have hcount_eq : ∀ (out : List ℚ) (hout : ∀ j < 2 * k + 1, out.getD j 0 = solveThreeOdd k d j)
          (i : Fin I.numAgents),
          k + 1 ≤ coverCount (RatBudgetInstance.listToRealAlloc m out)
            ((I.toRealInstance h).demand i) := by
        intro out hout i
        rw [coverCount_eq_card_filter]
        let ag : Fin 3 := ⟨i.val, by omega⟩
        have hc := hx_cov ag
        have hlist_card :
            ((List.range (2 * k + 1)).filter fun j =>
              decide (d ag j ≤ solveThreeOdd k d j)).length =
            (Finset.univ.filter fun j : Fin (2 * k + 1) =>
              d ag j.val ≤ solveThreeOdd k d j.val).card := by
          rw [Finset.card_filter,
            Fin.sum_univ_eq_sum_range (fun t => if d ag t ≤ solveThreeOdd k d t then 1 else 0)]
          have haux : ∀ r : ℕ,
              ((List.range r).filter fun j => decide (d ag j ≤ solveThreeOdd k d j)).length =
                ∑ t ∈ Finset.range r, (if d ag t ≤ solveThreeOdd k d t then 1 else 0) := by
            intro r; induction r with
            | zero => simp
            | succ s ih =>
              rw [List.range_succ, List.filter_append, List.length_append, ih,
                Finset.sum_range_succ]
              simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
              split_ifs <;> simp
          exact haux (2 * k + 1)
        rw [hlist_card] at hc
        let emb : Fin (2 * k + 1) ↪ Fin m :=
          ⟨fun j => ⟨j.val, by omega⟩, fun a b he => Fin.ext (by simpa using congrArg Fin.val he)⟩
        have hsub : (Finset.univ.filter fun j : Fin (2 * k + 1) =>
            d ag j.val ≤ solveThreeOdd k d j.val).map emb ⊆
            Finset.univ.filter (fun j : Fin m =>
              (I.toRealInstance h).demand i j ≤ RatBudgetInstance.listToRealAlloc m out j) := by
          intro j' hj'
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hj'
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hdem_ag i (emb j)]
          change ((d ag j.val : ℚ) : ℝ) ≤ ((out.getD j.val 0 : ℚ) : ℝ)
          rw [hout j.val j.isLt]
          exact Rat.cast_le.mpr (Finset.mem_filter.mp hj).2
        exact hc.trans (by simpa using Finset.card_le_card hsub)
      have hsolve_def : solveThreeAgentsHalf I =
          (if 2 * k + 1 == m then xs else xs ++ [0]) := by
        unfold solveThreeAgentsHalf
        have hm0f : (I.numProjects == 0) = false := beq_eq_false_iff_ne.mpr hm0
        have hm2f : decide (I.numProjects ≤ 2) = false := decide_eq_false hm2
        simp only [hm0f, hm2f, Bool.false_eq_true, ↓reduceIte]
        rfl
      rw [hsolve_def]
      rcases hk_cases with hodd | heven
      · rw [ite_eq_left (beq_iff_eq.mpr hodd)]
        refine ⟨hxs_len.trans hodd, ⟨fun j => ?_, ?_⟩, fun i => ?_⟩
        · have hjl : j.val < 2 * k + 1 := by have := j.isLt; omega
          simp only [RatBudgetInstance.listToRealAlloc_getD, hxs_get j.val hjl]
          exact_mod_cast hx_nn j.val hjl
        · rw [RatBudgetInstance.totalBudget_listToRealAlloc (hxs_len.trans hodd), hxs_eq]
          exact_mod_cast hx_sum
        · rw [BudgetDivisionInstance.satisfies_iff_covers, covers_half_iff]
          have hci := hcount_eq xs hxs_get i
          exact (show I.numProjects ≤ 2 * (k + 1) by omega).trans (Nat.mul_le_mul_left 2 hci)
      · have hne : (2 * k + 1 == m) = false := beq_eq_false_iff_ne.mpr (by omega)
        rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hlen2 : (xs ++ [0]).length = m := by simp [hxs_len]; omega
        have hget2 : ∀ j < 2 * k + 1, (xs ++ [0]).getD j 0 = solveThreeOdd k d j := by
          intro j hj
          have hjl : j < xs.length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hjl]
          simpa [List.getD_eq_getElem?_getD] using hxs_get j hj
        refine ⟨hlen2, ⟨fun j => ?_, ?_⟩, fun i => ?_⟩
        · by_cases hj : j.val < 2 * k + 1
          · simp only [RatBudgetInstance.listToRealAlloc_getD, hget2 j.val hj]
            exact_mod_cast hx_nn j.val hj
          · have hlast : j.val = xs.length := by have := j.isLt; omega
            simp [RatBudgetInstance.listToRealAlloc_getD, List.getD_eq_getElem?_getD, hlast]
        · rw [RatBudgetInstance.totalBudget_listToRealAlloc hlen2, List.sum_append,
            List.sum_singleton, add_zero, hxs_eq]
          exact_mod_cast hx_sum
        · rw [BudgetDivisionInstance.satisfies_iff_covers, covers_half_iff]
          have hci := hcount_eq (xs ++ [0]) hget2 i
          exact (show I.numProjects ≤ 2 * (k + 1) by omega).trans (Nat.mul_le_mul_left 2 hci)

/-- **Theorem 3 (combined existence and certified polynomial-time construction)** (`\label{thm3}`,
`techreport.tex:704-705, 1496-1766`): for `τ = m / 2` and `3` agents, (1) every real
`BudgetDivisionInstance 3 m` (`m ≥ 1`) admits a budget-feasible solution satisfying all three
agents, and (2) `solveThreeAgentsHalf` computes such a solution in polynomial time on every valid
rational `3`-agent instance. -/
theorem threeAgents_half_exists_and_polyTime :
    (∀ {m : ℕ}, 1 ≤ m → ∀ I : BudgetDivisionInstance 3 m, I.AllAgentsSat ((m : ℝ) / 2)) ∧
    ComputableInPolyTime solveThreeAgentsHalf encRatBudgetInstance (encList encRat) ∧
    (∀ (I : RatBudgetInstance) (h : I.IsValid), I.numAgents = 3 →
      (solveThreeAgentsHalf I).length = I.numProjects ∧
      IsBudgetFeasible (RatBudgetInstance.listToRealAlloc I.numProjects (solveThreeAgentsHalf I)) ∧
      (I.toRealInstance h).SatisfiesAll ((I.numProjects : ℝ) / 2)
        (RatBudgetInstance.listToRealAlloc I.numProjects (solveThreeAgentsHalf I))) :=
  ⟨fun hm I => allAgentsSat_half_le_three_agents le_rfl hm I,
    computableInPolyTime_solveThreeAgentsHalf,
    fun _ h hn => solveThreeAgentsHalf_spec h hn.le⟩

end Papers.arxiv_2502_00484
