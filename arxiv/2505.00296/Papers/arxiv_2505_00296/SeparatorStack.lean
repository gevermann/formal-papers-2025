module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhav Dhar, Ashlesha Hota, Palash Dey,
   Sudeshna Kolay, "Minimizing Envy and Maximizing Happiness in Graphical House Allocation",
   arXiv:2505.00296, https://arxiv.org/abs/2505.00296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00296.Defs
public import Papers.arxiv_2505_00296.ExactUtils
public import Papers.arxiv_2505_00296.RadixCounter
public import Papers.arxiv_2505_00296.SeparatorFind
public import Papers.arxiv_2505_00296.SeparatorCore
public import Papers.arxiv_2505_00296.SeparatorBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Tactic.Linarith

/-!
# Explicit-Stack DFS Execution for Algorithm 3 (`exact.tex:184-223`)

This module implements the explicit-stack depth-first search `sepInnerStep` simulating the
recursive procedure `OHAANR` (Algorithm 3) on any balanced-size subproblem `sub : SubInst`:
- `SepFrame`, `SepStackState`, `mkSepFrame`, `sepInnerStep`.
- `sepInner_spec`: strong induction on `sub.1.1.length` proving exact **OHAANR** / **OHAANR-H**
  optimality, polynomial frame/stack encoding-size invariants (`O((n + m + 1)^3)`), and the exact
  step-count bound `steps ≤ sepStepBound f sub.1.1.length` for any `f`-balanced-separable class
  with monotone `f`.
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD, hi]

/-! ## Explicit-Stack Types and Transition Function -/

/-- Result pair `((annotatedEnvy, happy), alloc)` returned by a subproblem frame. -/
abbrev SepRes := (ℕ × ℕ) × List ℕ

/-- Canonical bit-string encoding of `SepRes`. -/
@[expose] def encSepRes : SepRes ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encList encUnary)

/-- Explicit DFS call frame:
`(((phase, sub), ((k, ds), (S, (A₁, A₂)))), ((hs, bs), (best, res1)))`. -/
abbrev SepFrame :=
  ((ℕ × SubInst) × ((ℕ × List ℕ) × (List ℕ × (List ℕ × List ℕ)))) ×
    ((List ℕ × List Bool) × (Option SepRes × Option SepRes))

/-- Canonical bit-string encoding of `SepFrame`. -/
@[expose] def encSepFrame : SepFrame ↪ List Bool :=
  encPair
    (encPair (encPair encUnary encSubInst)
      (encPair (encPair encUnary (encList encUnary))
        (encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary)))))
    (encPair (encPair (encList encUnary) encBits)
      (encPair (encOption encSepRes) (encOption encSepRes)))

/-- Inner DFS machine state `(stack, lastReturn)`. -/
abbrev SepStackState := List SepFrame × Option SepRes

/-- Canonical bit-string encoding of `SepStackState`. -/
@[expose] def encSepStackState : SepStackState ↪ List Bool :=
  encPair (encList encSepFrame) (encOption encSepRes)

/-- Construct the initial Phase-0 call frame for subproblem `sub`. -/
@[expose] def mkSepFrame (sub : SubInst) : SepFrame :=
  (((0, sub), ((0, []), ([], ([], [])))), (([], []), (none, none)))

/-- Default dummy frame used with `List.getD`. -/
@[expose] def defaultSepFrame : SepFrame :=
  mkSepFrame (([], []), ([], []))

/-- Helper: advance `(hs, bs)` via `nextVcPair s`, either returning to Phase 1 or popping `best`. -/
@[expose] def sepAdvanceBranch (fr : SepFrame) (rest : List SepFrame)
    (best' : Option SepRes) : SepStackState :=
  let sub := fr.1.1.2
  let s := sub.1.1.length
  let sepData := fr.1.2
  let br := fr.2.1
  (nextVcPair s br).elim
    (rest, best')
    (fun br' => ((((1, sub), sepData), (br', (best', none))) :: rest, none))

/-- Single transition step of the explicit-stack DFS for Algorithm 3. -/
@[expose] def sepInnerStep (raw : GHAInstance.RawGHA) (ss : SepStackState) : SepStackState :=
  if ss.1.isEmpty then ss
  else
    let fr := ss.1.getD 0 defaultSepFrame
    let rest := ss.1.drop 1
    let phase := fr.1.1.1
    let sub := fr.1.1.2
    let A_sub := sub.1.1
    let s := A_sub.length
    if decide (s = 0) then
      (rest, some ((0, 0), List.replicate raw.1.1 0))
    else if decide (phase = 0) then
      let k := fr.1.2.1.1
      let ds := fr.1.2.1.2
      let S := sepExtractS A_sub k ds
      (rawFindBalancedSplit raw.1.1 raw.2.1 A_sub S).elim
        ((nextDigits s ds).elim
          (if decide (k < s) then
            ((((0, sub), ((k + 1, List.replicate (k + 1) 0), fr.1.2.2)), fr.2) :: rest, none)
          else (rest, none))
          (fun ds' => ((((0, sub), ((k, ds'), fr.1.2.2)), fr.2) :: rest, none)))
        (fun sp =>
          let fr' : SepFrame :=
            (((1, sub), ((k, ds), (S, sp))),
              ((List.replicate S.length 0, List.replicate s false), (none, none)))
          (fr' :: rest, none))
    else if decide (phase = 1) then
      let S := fr.1.2.2.1
      let A₁ := fr.1.2.2.2.1
      let A₂ := fr.1.2.2.2.2
      let hs := fr.2.1.1
      let bs := fr.2.1.2
      if sepBranchValid raw sub S A₁ hs bs then
        let ch := sepBuildChildren raw sub S A₁ A₂ hs bs
        let fr2 : SepFrame := (((2, sub), fr.1.2), fr.2)
        (mkSepFrame ch.1 :: fr2 :: rest, none)
      else
        sepAdvanceBranch fr rest fr.2.2.1
    else if decide (phase = 2) then
      let S := fr.1.2.2.1
      let A₁ := fr.1.2.2.2.1
      let A₂ := fr.1.2.2.2.2
      let hs := fr.2.1.1
      let bs := fr.2.1.2
      ss.2.elim
        (sepAdvanceBranch fr rest fr.2.2.1)
        (fun r1 =>
          let ch := sepBuildChildren raw sub S A₁ A₂ hs bs
          let fr3 : SepFrame := (((3, sub), fr.1.2), (fr.2.1, (fr.2.2.1, some r1)))
          (mkSepFrame ch.2 :: fr3 :: rest, none))
    else
      let S := fr.1.2.2.1
      let A₁ := fr.1.2.2.2.1
      let hs := fr.2.1.1
      let best := fr.2.2.1
      let best' := ss.2.elim best fun r2 =>
        fr.2.2.2.elim best fun r1 =>
          let alloc := sepMergeAlloc raw.1.1 S A₁ sub.1.2 hs r1.2 r2.2
          betterOHHAAN best
            (some ((rawSubAnnotatedEnvy raw sub alloc, rawSubHappy raw sub alloc), alloc))
      sepAdvanceBranch fr rest best'

theorem encSepStackState_eq (ss : SepStackState) :
    encSepStackState ss = encPair (encList encSepFrame) (encOption encSepRes) ss := rfl

theorem sepAdvanceBranch_eq (fr : SepFrame) (rest : List SepFrame) (best' : Option SepRes) :
    sepAdvanceBranch fr rest best' =
      (nextVcPair fr.1.1.2.1.1.length fr.2.1).elim (rest, best')
        (fun br' => ((((1, fr.1.1.2), fr.1.2), (br', (best', none))) :: rest, none)) := rfl

theorem sepInnerStep_eq (raw : GHAInstance.RawGHA) (ss : SepStackState) :
    sepInnerStep raw ss =
      if ss.1.isEmpty then ss
      else
        let fr := ss.1.getD 0 defaultSepFrame
        let rest := ss.1.drop 1
        let sub := fr.1.1.2
        let s := sub.1.1.length
        if decide (s = 0) then (rest, some ((0, 0), List.replicate raw.1.1 0))
        else if decide (fr.1.1.1 = 0) then
          let S := sepExtractS sub.1.1 fr.1.2.1.1 fr.1.2.1.2
          (rawFindBalancedSplit raw.1.1 raw.2.1 sub.1.1 S).elim
            ((nextDigits s fr.1.2.1.2).elim
              (if decide (fr.1.2.1.1 < s) then
                ((((0, sub), ((fr.1.2.1.1 + 1, List.replicate (fr.1.2.1.1 + 1) 0), fr.1.2.2)),
                  fr.2) :: rest, none)
              else (rest, none))
              (fun ds' => ((((0, sub), ((fr.1.2.1.1, ds'), fr.1.2.2)), fr.2) :: rest, none)))
            (fun sp =>
              ((((1, sub), ((fr.1.2.1.1, fr.1.2.1.2), (S, sp))),
                ((List.replicate S.length 0, List.replicate s false), (none, none))) :: rest, none))
        else if decide (fr.1.1.1 = 1) then
          if sepBranchValid raw sub fr.1.2.2.1 fr.1.2.2.2.1 fr.2.1.1 fr.2.1.2 then
            let ch := sepBuildChildren raw sub fr.1.2.2.1 fr.1.2.2.2.1 fr.1.2.2.2.2
              fr.2.1.1 fr.2.1.2
            (mkSepFrame ch.1 :: (((2, sub), fr.1.2), fr.2) :: rest, none)
          else sepAdvanceBranch fr rest fr.2.2.1
        else if decide (fr.1.1.1 = 2) then
          ss.2.elim (sepAdvanceBranch fr rest fr.2.2.1) fun r1 =>
            let ch := sepBuildChildren raw sub fr.1.2.2.1 fr.1.2.2.2.1 fr.1.2.2.2.2
              fr.2.1.1 fr.2.1.2
            (mkSepFrame ch.2 :: (((3, sub), fr.1.2), (fr.2.1, (fr.2.2.1, some r1))) :: rest, none)
        else
          let best' := ss.2.elim fr.2.2.1 fun r2 =>
            fr.2.2.2.elim fr.2.2.1 fun r1 =>
              let alloc := sepMergeAlloc raw.1.1 fr.1.2.2.1 fr.1.2.2.2.1 sub.1.2 fr.2.1.1 r1.2 r2.2
              betterOHHAAN fr.2.2.1
                (some ((rawSubAnnotatedEnvy raw sub alloc, rawSubHappy raw sub alloc), alloc))
          sepAdvanceBranch fr rest best' := rfl

/-! ## Size Invariants and Encoding Length Bounds -/

/-- Entry/length bound on a single `Option SepRes`. -/
@[expose] def ResBounded (n m : ℕ) : Option SepRes → Prop
  | none => True
  | some ((e, h), alloc) => e ≤ n ∧ h ≤ n ∧ alloc.length = n ∧ ∀ v ∈ alloc, v ≤ m

/-- Entry/length bound on a single `SepFrame`. -/
@[expose] def FrameBounded (n m : ℕ) (fr : SepFrame) : Prop :=
  fr.1.1.1 ≤ 3 ∧
  fr.1.1.2.1.1.length ≤ n ∧ (∀ a ∈ fr.1.1.2.1.1, a ≤ n) ∧
  fr.1.1.2.1.2.length ≤ m ∧ (∀ h ∈ fr.1.1.2.1.2, h ≤ m) ∧
  fr.1.1.2.2.1.length = n * m ∧ fr.1.1.2.2.2.length = n ∧
  fr.1.2.1.1 ≤ n ∧ fr.1.2.1.2.length ≤ n ∧ (∀ d ∈ fr.1.2.1.2, d ≤ n) ∧
  fr.1.2.2.1.length ≤ n ∧ (∀ a ∈ fr.1.2.2.1, a ≤ n) ∧
  fr.1.2.2.2.1.length ≤ n ∧ (∀ a ∈ fr.1.2.2.2.1, a ≤ n) ∧
  fr.1.2.2.2.2.length ≤ n ∧ (∀ a ∈ fr.1.2.2.2.2, a ≤ n) ∧
  fr.2.1.1.length ≤ n ∧ (∀ d ∈ fr.2.1.1, d ≤ n) ∧ fr.2.1.2.length ≤ n ∧
  ResBounded n m fr.2.2.1 ∧ ResBounded n m fr.2.2.2

private theorem mul_add_three_le (a b c : ℕ) (ha : a ≤ b) (hb : b ≤ c) :
    a * (2 * b + 3) + 1 ≤ 4 * (c + 1) ^ 2 := by
  have h1 : a * (2 * b + 3) ≤ c * (2 * c + 3) :=
    Nat.mul_le_mul (ha.trans hb) (by omega)
  nlinarith

theorem length_encList_unary_le (l : List ℕ) (B : ℕ) (hB : ∀ v ∈ l, v ≤ B) :
    (encList encUnary l).length ≤ l.length * (2 * B + 3) + 1 := by
  have h1 := length_encList_le_of_forall (enc := encUnary) l (B := B) (fun v hv => by
    rw [encUnary_apply, List.length_replicate]; exact hB v hv)
  have h2 : l.length * (2 * B + 1) ≤ l.length * (2 * B + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem length_encOption_sepRes_le {n m : ℕ} {r : Option SepRes} (hr : ResBounded n m r) :
    (encOption encSepRes r).length ≤ 8 * (n + m + 1) ^ 2 := by
  cases r with
  | none =>
    simp [encOption_none]
  | some p =>
    rcases p with ⟨⟨e, h⟩, alloc⟩
    obtain ⟨he, hh, hlen, hall⟩ := hr
    have hal := length_encList_unary_le alloc m hall
    rw [hlen] at hal
    simp only [encOption_some, List.length_cons, encSepRes, length_encPair, encUnary_apply,
      List.length_replicate]
    nlinarith

theorem length_encSepFrame_le {n m : ℕ} {fr : SepFrame} (hf : FrameBounded n m fr) :
    (encSepFrame fr).length ≤ 600 * (n + m + 1) ^ 2 := by
  obtain ⟨hph, hAl, hAb, hHl, hHb, hFl, hBl, hk, hdsl, hdsb,
    hSl, hSb, hA1l, hA1b, hA2l, hA2b, hhsl, hhsb, hbsl, hbest, hres1⟩ := hf
  have h1 := (length_encList_unary_le fr.1.1.2.1.1 n hAb).trans
    (mul_add_three_le _ n (n + m) hAl (by omega))
  have h2 := (length_encList_unary_le fr.1.1.2.1.2 m hHb).trans
    (mul_add_three_le _ m (n + m) hHl (by omega))
  have h3 := (length_encList_unary_le fr.1.2.1.2 n hdsb).trans
    (mul_add_three_le _ n (n + m) hdsl (by omega))
  have h4 := (length_encList_unary_le fr.1.2.2.1 n hSb).trans
    (mul_add_three_le _ n (n + m) hSl (by omega))
  have h5 := (length_encList_unary_le fr.1.2.2.2.1 n hA1b).trans
    (mul_add_three_le _ n (n + m) hA1l (by omega))
  have h6 := (length_encList_unary_le fr.1.2.2.2.2 n hA2b).trans
    (mul_add_three_le _ n (n + m) hA2l (by omega))
  have h7 := (length_encList_unary_le fr.2.1.1 n hhsb).trans
    (mul_add_three_le _ n (n + m) hhsl (by omega))
  have h8 := length_encOption_sepRes_le hbest
  have h9 := length_encOption_sepRes_le hres1
  have hnm : n * m ≤ (n + m + 1) ^ 2 := by nlinarith
  have hS_ge : 1 ≤ (n + m + 1) ^ 2 := Nat.one_le_pow 2 (n + m + 1) (by omega)
  have hn_le : n ≤ (n + m + 1) ^ 2 := by nlinarith
  simp only [encSepFrame, encSubInst_eq, length_encPair, encUnary_apply, List.length_replicate,
    encBits_apply, hFl, hBl]
  omega

theorem length_encList_sepFrame_le {n m : ℕ} {stk : List SepFrame}
    (hall : ∀ fr ∈ stk, FrameBounded n m fr) :
    (encList encSepFrame stk).length ≤ stk.length * (1200 * (n + m + 1) ^ 2 + 3) + 1 := by
  have h1 := length_encList_le_of_forall (enc := encSepFrame) stk (B := 600 * (n + m + 1) ^ 2)
    (fun fr hfr => length_encSepFrame_le (hall fr hfr))
  have h2 : stk.length * (2 * (600 * (n + m + 1) ^ 2) + 1) ≤
      stk.length * (1200 * (n + m + 1) ^ 2 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-! ## Helper Lemmas on `betterOHHAAN` and `mkSepFrame` -/

private theorem frameBounded_mkSepFrame {x : GHAInstance} {sub : SubInst}
    (hsub : ValidSubInst x sub) : FrameBounded x.numAgents x.numHouses (mkSepFrame sub) := by
  have hAl : sub.1.1.length ≤ x.numAgents := by
    rw [← List.toFinset_card_of_nodup hsub.2.1]
    have hsub_fin : sub.1.1.toFinset ⊆ (Finset.range x.numAgents) := fun a ha =>
      Finset.mem_range.mpr (hsub.2.2.1 a (List.mem_toFinset.mp ha))
    exact (Finset.card_le_card hsub_fin).trans (by simp)
  have hHl : sub.1.2.length ≤ x.numHouses := by
    rw [← List.toFinset_card_of_nodup hsub.2.2.2.1]
    have hsub_fin : sub.1.2.toFinset ⊆ (Finset.range x.numHouses) := fun h hh =>
      Finset.mem_range.mpr (hsub.2.2.2.2.1 h (List.mem_toFinset.mp hh))
    exact (Finset.card_le_card hsub_fin).trans (by simp)
  unfold FrameBounded mkSepFrame
  dsimp only
  refine ⟨by omega, hAl, fun a ha => (hsub.2.2.1 a ha).le,
    hHl, fun h hh => (hsub.2.2.2.2.1 h hh).le, hsub.2.2.2.2.2.1, hsub.2.2.2.2.2.2,
    by omega, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, by simp, trivial, trivial⟩

/-- Soundness predicate for a running `Option SepRes` accumulator on `sub`. -/
private def AccSound (x : GHAInstance) (sub : SubInst) : Option SepRes → Prop
  | none => True
  | some ((e, h), alloc) =>
    ValidSubAlloc x sub alloc ∧
    e = rawSubAnnotatedEnvy x.toRaw sub alloc ∧
    h = rawSubHappy x.toRaw sub alloc

private theorem resBounded_of_accSound {x : GHAInstance} {sub : SubInst}
    (hsub : ValidSubInst x sub) {r : Option SepRes}
    (hs : AccSound x sub r)
    (hall : ∀ p, r = some p → ∀ v ∈ p.2, v ≤ x.numHouses) :
    ResBounded x.numAgents x.numHouses r := by
  cases r with
  | none => trivial
  | some p =>
    rcases p with ⟨⟨e, h⟩, alloc⟩
    obtain ⟨hval, rfl, rfl⟩ := hs
    have hAl : sub.1.1.length ≤ x.numAgents := by
      rw [← List.toFinset_card_of_nodup hsub.2.1]
      exact (Finset.card_le_card fun a ha =>
        Finset.mem_range.mpr (hsub.2.2.1 a (List.mem_toFinset.mp ha))).trans (by simp)
    refine ⟨?_, ?_, hval.1, hall _ rfl⟩
    · exact (List.length_filter_le _ _).trans hAl
    · exact (List.length_filter_le _ _).trans hAl

private theorem betterOHHAAN_accSound {x : GHAInstance} {sub : SubInst} {cur cand : Option SepRes}
    (hcur : AccSound x sub cur) (hcand : AccSound x sub cand) :
    AccSound x sub (betterOHHAAN cur cand) := by
  cases cur with
  | none => cases cand <;> simpa [betterOHHAAN_eq] using hcand
  | some c =>
    cases cand with
    | none => simpa [betterOHHAAN_eq] using hcur
    | some d =>
      simp only [betterOHHAAN_eq, Option.elim_some]
      split_ifs <;> assumption

private theorem betterOHHAAN_resBounded {n m : ℕ} {cur cand : Option SepRes}
    (hcur : ResBounded n m cur) (hcand : ResBounded n m cand) :
    ResBounded n m (betterOHHAAN cur cand) := by
  cases cur with
  | none => cases cand <;> simpa [betterOHHAAN_eq] using hcand
  | some c =>
    cases cand with
    | none => simpa [betterOHHAAN_eq] using hcur
    | some d =>
      simp only [betterOHHAAN_eq, Option.elim_some]
      split_ifs <;> assumption

private theorem betterOHHAAN_dominates_cand {cur : Option SepRes} {e h : ℕ} {alloc : List ℕ} :
    ∃ e' h' alloc',
      betterOHHAAN cur (some ((e, h), alloc)) = some ((e', h'), alloc') ∧
      e' ≤ e ∧ (e' = e → h ≤ h') := by
  cases cur with
  | none => exact ⟨e, h, alloc, rfl, le_rfl, fun _ => le_rfl⟩
  | some p =>
    rcases p with ⟨⟨ec, hc⟩, ac⟩
    simp only [betterOHHAAN_eq, Option.elim_some]
    split_ifs with hcond
    · exact ⟨e, h, alloc, rfl, le_rfl, fun _ => le_rfl⟩
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨ec, hc, ac, rfl, by omega, fun hEq => by omega⟩

private theorem betterOHHAAN_monotone_cur {cur cand : Option SepRes} {ec hc : ℕ} {ac : List ℕ}
    (hcur : cur = some ((ec, hc), ac)) :
    ∃ e' h' alloc',
      betterOHHAAN cur cand = some ((e', h'), alloc') ∧
      e' ≤ ec ∧ (e' = ec → hc ≤ h') := by
  subst hcur
  cases cand with
  | none => exact ⟨ec, hc, ac, rfl, le_rfl, fun _ => le_rfl⟩
  | some p =>
    rcases p with ⟨⟨ed, hd⟩, ad⟩
    simp only [betterOHHAAN_eq, Option.elim_some]
    by_cases hcond : (decide (ed < ec) || (decide (ed = ec) && decide (hc < hd))) = true
    · rw [hcond]; simp only [↓reduceIte]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨ed, hd, ad, rfl, by omega, fun hEq => by omega⟩
    · rw [Bool.eq_false_iff.mpr hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨ec, hc, ac, rfl, le_rfl, fun _ => le_rfl⟩

/-! ## Phase 0 Separator Search Simulation -/

/-- Given `ValidSubInst x sub` with `0 < s`, Phase 0 always succeeds in finding a valid balanced
separation `(S, A₁, A₂)` at the lexicographically first `(k₀, t₀)` (`k₀ ≤ s`, `t₀ < s^{k₀}`),
and if `GClass` is `f`-balanced-separable with `GClass x.graph`, then `k₀ ≤ f s` and the number
of Phase-0 steps is at most `(s + 1) * s ^ f s`. -/
private theorem sepPhase0_spec {x : GHAInstance} {sub : SubInst}
    (hsub : ValidSubInst x sub) (hs_pos : 0 < sub.1.1.length) :
    let A_sub := sub.1.1
    let s := A_sub.length
    ∃ (pSteps k₀ t₀ : ℕ) (S A₁ A₂ : List ℕ),
      1 ≤ pSteps ∧ k₀ ≤ s ∧ t₀ < s ^ k₀ ∧
      S = sepExtractS A_sub k₀ (digitsOfNat s k₀ t₀) ∧
      rawFindBalancedSplit x.numAgents x.adjBits A_sub S = some (A₁, A₂) ∧
      S.length ≤ k₀ ∧
      pSteps = (∑ j ∈ Finset.range k₀, s ^ j) + t₀ + 1 ∧
      (∀ (GClass : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (f : ℕ → ℕ),
        IsBalancedSeparable GClass f → GClass x.graph →
        k₀ ≤ f s ∧ pSteps ≤ (s + 1) * s ^ f s) ∧
      ∀ (rest : List SepFrame) (ret₀ : Option SepRes),
        (sepInnerStep x.toRaw)^[pSteps] (mkSepFrame sub :: rest, ret₀) =
          ((((1, sub), ((k₀, digitsOfNat s k₀ t₀), (S, (A₁, A₂)))),
            ((List.replicate S.length 0, List.replicate s false), (none, none))) :: rest, none) ∧
        ∀ j < pSteps,
          let stj := (sepInnerStep x.toRaw)^[j] (mkSepFrame sub :: rest, ret₀)
          stj.1.length = rest.length + 1 ∧
          (∀ fr ∈ stj.1, fr ∈ rest ∨ FrameBounded x.numAgents x.numHouses fr) ∧
          (j = 0 → stj.2 = ret₀) ∧ (0 < j → stj.2 = none) := by
  set A_sub := sub.1.1
  set s := A_sub.length
  have hAl_n : s ≤ x.numAgents := by
    change A_sub.length ≤ x.numAgents
    rw [← List.toFinset_card_of_nodup hsub.2.1]
    exact (Finset.card_le_card fun a ha =>
      Finset.mem_range.mpr (hsub.2.2.1 a (List.mem_toFinset.mp ha))).trans (by simp)
  -- Existence of a match at `k = s` (`S = A_sub`, `V₁ = ∅, V₂ = ∅`).
  have hex_match : ∃ k, k ≤ s ∧ ∃ t < s ^ k,
      (rawFindBalancedSplit x.numAgents x.adjBits A_sub
        (sepExtractS A_sub k (digitsOfNat s k t))).isSome = true := by
    obtain ⟨t, ht, ht_eq⟩ := exists_nat_digitsOfNat_eq hs_pos s (fun i : Fin s => i)
    refine ⟨s, le_rfl, t, ht, ?_⟩
    have hSeq : sepExtractS A_sub s (digitsOfNat s s t) = A_sub := by
      rw [sepExtractS_eq]
      refine List.filter_eq_self.mpr fun a ha => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      refine List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
      have hti : (digitsOfNat s s t).getD i 0 = i := ht_eq ⟨i, hi⟩
      rw [hti, list_getD_eq_getElem A_sub 0 hi]
      simp
    rw [hSeq]
    exact rawFindBalancedSplit_complete x A_sub A_sub hsub.2.2.1 hsub.2.1 ∅ ∅
      (Finset.disjoint_empty_left _) (fun _ _ hnot => absurd (by assumption) hnot)
      (by simp) (by simp) (by simp) (by simp) (by simp)
  classical
  let k₀ := Nat.find hex_match
  have hk₀_spec := Nat.find_spec hex_match
  have hk₀_le_s : k₀ ≤ s := hk₀_spec.1
  have hk₀_min : ∀ k < k₀, ∀ t < s ^ k,
      rawFindBalancedSplit x.numAgents x.adjBits A_sub
        (sepExtractS A_sub k (digitsOfNat s k t)) = none := by
    intro k hk t ht
    by_contra hne
    have his : (rawFindBalancedSplit x.numAgents x.adjBits A_sub
        (sepExtractS A_sub k (digitsOfNat s k t))).isSome = true :=
      Option.isSome_iff_ne_none.mpr hne
    exact Nat.find_min hex_match hk ⟨by omega, t, ht, his⟩
  let t₀ := Nat.find hk₀_spec.2
  have ht₀_spec := Nat.find_spec hk₀_spec.2
  have ht₀_lt : t₀ < s ^ k₀ := ht₀_spec.1
  have ht₀_min : ∀ t < t₀,
      rawFindBalancedSplit x.numAgents x.adjBits A_sub
        (sepExtractS A_sub k₀ (digitsOfNat s k₀ t)) = none := by
    intro t ht
    by_contra hne
    exact Nat.find_min hk₀_spec.2 ht ⟨by omega, Option.isSome_iff_ne_none.mpr hne⟩
  set S := sepExtractS A_sub k₀ (digitsOfNat s k₀ t₀)
  obtain ⟨⟨A₁, A₂⟩, hsplit_eq⟩ := Option.isSome_iff_exists.mp ht₀_spec.2
  -- Show that for any `f`-balanced-separable class containing `x.graph`, `k₀ ≤ f s`.
  have hk₀_le_f : ∀ (GClass : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (f : ℕ → ℕ),
      IsBalancedSeparable GClass f → GClass x.graph → k₀ ≤ f s := by
    intro GClass f hsep hGx
    let emb : Fin s ↪ Fin x.numAgents :=
      ⟨fun i => ⟨A_sub[i.val], hsub.2.2.1 _ (List.getElem_mem i.isLt)⟩, fun i j hij => by
        have hval : A_sub[i.val] = A_sub[j.val] := Fin.mk.inj hij
        exact List.nodup_iff_injective_getElem.mp hsub.2.1 hval⟩
    let H : SimpleGraph (Fin s) := x.graph.comap emb
    have hGH : GClass H := hsep.1 x.graph H hGx ⟨emb, fun _ _ => Iff.rfl⟩
    obtain ⟨Sfin, V1fin, V2fin, hdisjS1, hdisjS2, hdisj12, hunion, hScard, hbal1, hbal2,
      hnoedge⟩ := hsep.2 H hGH
    have hk_le : Sfin.card ≤ s := (Finset.card_le_univ Sfin).trans (by simp)
    let eS : Fin Sfin.card ≃ Sfin := (Fintype.equivFinOfCardEq (Fintype.card_coe Sfin)).symm
    obtain ⟨t, ht, ht_eq⟩ := exists_nat_digitsOfNat_eq hs_pos Sfin.card (fun i => (eS i).val)
    set St := sepExtractS A_sub Sfin.card (digitsOfNat s Sfin.card t)
    have hSt_iff : ∀ i : Fin s, (emb i).val ∈ St ↔ i ∈ Sfin := by
      intro i
      simp only [St, sepExtractS_eq, List.mem_filter, List.any_eq_true, List.mem_range,
        decide_eq_true_eq]
      constructor
      · rintro ⟨_, idx, hidx, heq⟩
        rw [ht_eq ⟨idx, hidx⟩, list_getD_eq_getElem A_sub 0 (eS ⟨idx, hidx⟩).val.isLt] at heq
        dsimp only [emb] at heq
        have hfin : (eS ⟨idx, hidx⟩).val = i :=
          List.nodup_iff_injective_getElem.mp hsub.2.1 heq
        rw [← hfin]; exact (eS ⟨idx, hidx⟩).property
      · intro hi
        refine ⟨List.getElem_mem i.isLt, (eS.symm ⟨i, hi⟩).val, (eS.symm ⟨i, hi⟩).isLt, ?_⟩
        rw [ht_eq (eS.symm ⟨i, hi⟩)]
        have h1 : (eS (eS.symm ⟨i, hi⟩)).val = i := congrArg Subtype.val (eS.apply_symm_apply _)
        rw [h1, list_getD_eq_getElem A_sub 0 i.isLt]
        rfl
    let V₁ : Finset (Fin x.numAgents) := V1fin.map emb
    let V₂ : Finset (Fin x.numAgents) := V2fin.map emb
    have hdisjV : Disjoint V₁ V₂ := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨i, hi1, rfl⟩ := Finset.mem_map.mp ha1
      obtain ⟨j, hj2, heq⟩ := Finset.mem_map.mp ha2
      have hij : j = i := emb.injective heq
      subst hij
      exact Finset.disjoint_left.mp hdisj12 hi1 hj2
    have hcomp : (rawFindBalancedSplit x.numAgents x.adjBits A_sub St).isSome = true := by
      refine rawFindBalancedSplit_complete x A_sub St hsub.2.2.1 hsub.2.1 V₁ V₂
        hdisjV ?_ ?_ ?_ ?_ ?_ ?_
      · intro a haA haNotSt
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem haA
        have ha_eq : emb ⟨i, hi⟩ = a := Fin.ext hget
        have hnotS : (⟨i, hi⟩ : Fin s) ∉ Sfin := fun h =>
          haNotSt (ha_eq ▸ (hSt_iff ⟨i, hi⟩).mpr h)
        have hmem_u : (⟨i, hi⟩ : Fin s) ∈ Sfin ∪ V1fin ∪ V2fin := hunion.symm ▸ Finset.mem_univ _
        simp only [Finset.mem_union] at hmem_u
        rcases hmem_u with (h | h) | h
        · exact absurd h hnotS
        · exact Or.inl (Finset.mem_map.mpr ⟨⟨i, hi⟩, h, ha_eq⟩)
        · exact Or.inr (Finset.mem_map.mpr ⟨⟨i, hi⟩, h, ha_eq⟩)
      · intro a ha1
        obtain ⟨i, hi1, rfl⟩ := Finset.mem_map.mp ha1
        exact ⟨List.getElem_mem i.isLt, fun h =>
          Finset.disjoint_left.mp hdisjS1 ((hSt_iff i).mp h) hi1⟩
      · intro a ha2
        obtain ⟨i, hi2, rfl⟩ := Finset.mem_map.mp ha2
        exact ⟨List.getElem_mem i.isLt, fun h =>
          Finset.disjoint_left.mp hdisjS2 ((hSt_iff i).mp h) hi2⟩
      · rw [Finset.card_map]; simpa [Fintype.card_fin] using hbal1
      · rw [Finset.card_map]; simpa [Fintype.card_fin] using hbal2
      · intro u hu1 v hv2
        obtain ⟨i, hi1, rfl⟩ := Finset.mem_map.mp hu1
        obtain ⟨j, hj2, rfl⟩ := Finset.mem_map.mp hv2
        exact hnoedge i hi1 j hj2
    exact (Nat.find_min' hex_match ⟨hk_le, t, ht, hcomp⟩).trans hScard
  -- Exact Phase-0 step simulation helper: stepping through `ds` for a given `k ≤ s`.
  have hmkB := frameBounded_mkSepFrame hsub
  have hframe0_B : ∀ k ≤ s, ∀ t < s ^ k,
      FrameBounded x.numAgents x.numHouses
        (((0, sub), ((k, digitsOfNat s k t), ([], ([], [])))), (([], []), (none, none))) := by
    intro k hk t _
    unfold FrameBounded
    dsimp only
    refine ⟨by omega, hmkB.2.1, hmkB.2.2.1, hmkB.2.2.2.1, hmkB.2.2.2.2.1,
      hmkB.2.2.2.2.2.1, hmkB.2.2.2.2.2.2.1, by omega, by rw [length_digitsOfNat]; omega,
      fun d hd => by have := lt_of_mem_digitsOfNat hs_pos hd; omega,
      by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      trivial, trivial⟩
  have hstep_none : ∀ (k : ℕ) (hk : k ≤ s) (t : ℕ) (ht : t < s ^ k)
      (hnone : rawFindBalancedSplit x.numAgents x.adjBits A_sub
        (sepExtractS A_sub k (digitsOfNat s k t)) = none)
      (rest : List SepFrame) (ret : Option SepRes),
      sepInnerStep x.toRaw
        ((((0, sub), ((k, digitsOfNat s k t), ([], ([], [])))), (([], []), (none, none))) :: rest,
          ret) =
      if t + 1 < s ^ k then
        ((((0, sub), ((k, digitsOfNat s k (t + 1)), ([], ([], [])))), (([], []), (none, none))) ::
          rest, none)
      else if k < s then
        ((((0, sub), ((k + 1, digitsOfNat s (k + 1) 0), ([], ([], [])))),
          (([], []), (none, none))) :: rest, none)
      else (rest, none) := by
    intro k hk t ht hnone rest ret
    unfold sepInnerStep
    simp only [GHAInstance.toRaw_eq]
    have hsn0 : sub.1.1.length ≠ 0 := Nat.ne_of_gt hs_pos
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero,
      List.drop_succ_cons, List.drop_zero, hsn0, decide_false, decide_true]
    change (rawFindBalancedSplit x.numAgents x.adjBits A_sub
      (sepExtractS A_sub k (digitsOfNat s k t))).elim _ _ = _
    rw [hnone, Option.elim_none]
    by_cases hlt : t + 1 < s ^ k
    · rw [nextDigits_digitsOfNat_of_lt hs_pos hlt, Option.elim_some]
      simp only [hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]
      have hteq : t = s ^ k - 1 := by omega
      rw [hteq, nextDigits_digitsOfNat_last hs_pos, Option.elim_none]
      by_cases hks : k < s
      · have hks' : k < sub.1.1.length := hks
        simp only [hks, hks', decide_true, ↓reduceIte, digitsOfNat_zero]
      · have hks' : ¬ k < sub.1.1.length := hks
        simp only [hks, hks', decide_false, Bool.false_eq_true, ↓reduceIte]
  -- Simulate `t` steps within a single `k ≤ s` (when all `0 ≤ i < t` return `none`).
  have hrun_within : ∀ (k : ℕ) (hk : k ≤ s) (t : ℕ) (ht : t < s ^ k)
      (hall : ∀ i < t, rawFindBalancedSplit x.numAgents x.adjBits A_sub
        (sepExtractS A_sub k (digitsOfNat s k i)) = none)
      (rest : List SepFrame) (ret : Option SepRes),
      (sepInnerStep x.toRaw)^[t]
        ((((0, sub), ((k, digitsOfNat s k 0), ([], ([], [])))), (([], []), (none, none))) :: rest,
          ret) =
        ((((0, sub), ((k, digitsOfNat s k t), ([], ([], [])))), (([], []), (none, none))) :: rest,
          if t = 0 then ret else none) ∧
      ∀ j < t,
        let stj := (sepInnerStep x.toRaw)^[j]
          ((((0, sub), ((k, digitsOfNat s k 0), ([], ([], [])))), (([], []), (none, none))) ::
            rest, ret)
        stj.1.length = rest.length + 1 ∧
        (∀ fr ∈ stj.1, fr ∈ rest ∨ FrameBounded x.numAgents x.numHouses fr) ∧
        (j = 0 → stj.2 = ret) ∧ (0 < j → stj.2 = none) := by
    intro k hk t
    induction t with
    | zero =>
      intro _ _ rest ret
      exact ⟨by simp, fun j hj => by omega⟩
    | succ t ih =>
      intro ht hall rest ret
      obtain ⟨hend, hmid⟩ := ih (by omega) (fun i hi => hall i (by omega)) rest ret
      refine ⟨?_, fun j hj => ?_⟩
      · rw [Function.iterate_succ_apply', hend,
          hstep_none k hk t (by omega) (hall t (by omega))]
        simp [ht]
      · by_cases hjt : j < t
        · exact hmid j hjt
        · have hjeq : j = t := by omega
          subst hjeq
          rw [hend]
          refine ⟨by simp, ?_, fun h0 => by simp [h0], fun h0 => by simp [Nat.ne_of_gt h0]⟩
          intro fr hfr
          simp only [List.mem_cons] at hfr
          rcases hfr with rfl | hrest
          · exact Or.inr (hframe0_B k hk j (by omega))
          · exact Or.inl hrest
  -- Simulate full scan over `0 ≤ k < m` (when `m ≤ k₀`).
  have hrun_outer : ∀ (m : ℕ) (hm : m ≤ k₀) (rest : List SepFrame) (ret : Option SepRes),
      (sepInnerStep x.toRaw)^[∑ j ∈ Finset.range m, s ^ j] (mkSepFrame sub :: rest, ret) =
        ((((0, sub), ((m, digitsOfNat s m 0), ([], ([], [])))), (([], []), (none, none))) :: rest,
          if m = 0 then ret else none) ∧
      ∀ j < ∑ r ∈ Finset.range m, s ^ r,
        let stj := (sepInnerStep x.toRaw)^[j] (mkSepFrame sub :: rest, ret)
        stj.1.length = rest.length + 1 ∧
        (∀ fr ∈ stj.1, fr ∈ rest ∨ FrameBounded x.numAgents x.numHouses fr) ∧
        (j = 0 → stj.2 = ret) ∧ (0 < j → stj.2 = none) := by
    intro m
    induction m with
    | zero =>
      intro _ rest ret
      exact ⟨by simp [mkSepFrame, digitsOfNat_zero], fun j hj => by simp at hj⟩
    | succ m ih =>
      intro hm rest ret
      obtain ⟨hend, hmid⟩ := ih (by omega) rest ret
      have hpos_m : 0 < s ^ m := Nat.pow_pos hs_pos
      have hm_lt_s : m < s := by omega
      have hsum_succ : ∑ j ∈ Finset.range (m + 1), s ^ j =
          (∑ j ∈ Finset.range m, s ^ j) + s ^ m := Finset.sum_range_succ _ m
      obtain ⟨hw_end, hw_mid⟩ := hrun_within m (by omega) (s ^ m - 1) (by omega)
        (fun i hi => hk₀_min m (by omega) i (by omega)) rest (if m = 0 then ret else none)
      have hlast_step : sepInnerStep x.toRaw
          ((((0, sub), ((m, digitsOfNat s m (s ^ m - 1)), ([], ([], [])))),
            (([], []), (none, none))) :: rest,
            if s ^ m - 1 = 0 then (if m = 0 then ret else none) else none) =
          ((((0, sub), ((m + 1, digitsOfNat s (m + 1) 0), ([], ([], [])))),
            (([], []), (none, none))) :: rest, none) := by
        rw [hstep_none m (by omega) (s ^ m - 1) (by omega) (hk₀_min m (by omega) _ (by omega))]
        have hnotlt : ¬ s ^ m - 1 + 1 < s ^ m := by omega
        simp only [hnotlt, hm_lt_s, ↓reduceIte]
      refine ⟨?_, fun j hj => ?_⟩
      · rw [hsum_succ, show s ^ m = (s ^ m - 1) + 1 by omega, ← Nat.add_assoc,
          Function.iterate_succ_apply', Nat.add_comm (∑ _ ∈ _, _), Function.iterate_add_apply,
          hend, hw_end, hlast_step]
        simp
      · rw [hsum_succ] at hj
        by_cases hj1 : j < ∑ r ∈ Finset.range m, s ^ r
        · exact hmid j hj1
        · set j' := j - ∑ r ∈ Finset.range m, s ^ r
          have hj_eq : j = j' + ∑ r ∈ Finset.range m, s ^ r := by omega
          rw [hj_eq, Function.iterate_add_apply, hend]
          by_cases hj2 : j' < s ^ m - 1
          · obtain ⟨hl, hb, h0, hp⟩ := hw_mid j' hj2
            refine ⟨hl, hb, fun hj0 => ?_, fun hjp => ?_⟩
            · have hm0 : m = 0 := by
                by_contra hne
                have h1 : 1 ≤ ∑ r ∈ Finset.range m, s ^ r := by
                  cases m with
                  | zero => exact absurd rfl hne
                  | succ m' => rw [Finset.sum_range_succ']; simp
                omega
              have hj'0 : j' = 0 := by omega
              rw [h0 hj'0]; simp only [hm0, ↓reduceIte]
            · by_cases hj'0 : j' = 0
              · have hm_pos : m ≠ 0 := by
                  intro hm0; subst hm0; simp at hj_eq; omega
                rw [h0 hj'0]; simp only [hm_pos, ↓reduceIte]
              · exact hp (by omega)
          · have hj'_eq : j' = s ^ m - 1 := by omega
            rw [hj'_eq, hw_end]
            refine ⟨by simp, fun fr hfr => ?_, fun hj0 => ?_, fun hjp => ?_⟩
            · simp only [List.mem_cons] at hfr
              rcases hfr with rfl | hrest
              · exact Or.inr (hframe0_B m (by omega) _ (by omega))
              · exact Or.inl hrest
            · have hm0 : m = 0 := by
                by_contra hne
                have h1 : 1 ≤ ∑ r ∈ Finset.range m, s ^ r := by
                  cases m with
                  | zero => exact absurd rfl hne
                  | succ m' => rw [Finset.sum_range_succ']; simp
                omega
              subst hm0; simp
            · split_ifs with h1 h2
              · subst h2; simp at hj'_eq hj_eq; omega
              · rfl
              · rfl
  -- Combine `hrun_outer k₀` + `hrun_within k₀ t₀` + final match step!
  set pSteps := (∑ j ∈ Finset.range k₀, s ^ j) + t₀ + 1
  refine ⟨pSteps, k₀, t₀, S, A₁, A₂, by omega, hk₀_le_s, ht₀_lt, rfl, hsplit_eq,
    sepExtractS_length_le hsub.2.1 k₀ _, rfl, ?_, ?_⟩
  · intro GClass f hsep hGx
    have hkf := hk₀_le_f GClass f hsep hGx
    refine ⟨hkf, ?_⟩
    have hsum_le : ∑ j ∈ Finset.range k₀, s ^ j ≤ k₀ * s ^ k₀ := by
      calc ∑ j ∈ Finset.range k₀, s ^ j
          ≤ ∑ _j ∈ Finset.range k₀, s ^ k₀ := Finset.sum_le_sum fun j hj =>
            Nat.pow_le_pow_right hs_pos (le_of_lt (Finset.mem_range.mp hj))
        _ = k₀ * s ^ k₀ := by simp
    have hpow_le : s ^ k₀ ≤ s ^ f s := Nat.pow_le_pow_right hs_pos hkf
    have h1 : pSteps ≤ (k₀ + 1) * s ^ k₀ := by
      change (∑ j ∈ Finset.range k₀, s ^ j) + t₀ + 1 ≤ (k₀ + 1) * s ^ k₀
      have : t₀ + 1 ≤ s ^ k₀ := ht₀_lt
      nlinarith
    exact h1.trans (Nat.mul_le_mul (by omega) hpow_le)
  · intro rest ret₀
    obtain ⟨ho_end, ho_mid⟩ := hrun_outer k₀ le_rfl rest ret₀
    obtain ⟨hw_end, hw_mid⟩ := hrun_within k₀ hk₀_le_s t₀ ht₀_lt ht₀_min rest
      (if k₀ = 0 then ret₀ else none)
    have hmatch_step : sepInnerStep x.toRaw
        ((((0, sub), ((k₀, digitsOfNat s k₀ t₀), ([], ([], [])))), (([], []), (none, none))) ::
          rest, if t₀ = 0 then (if k₀ = 0 then ret₀ else none) else none) =
        ((((1, sub), ((k₀, digitsOfNat s k₀ t₀), (S, (A₁, A₂)))),
          ((List.replicate S.length 0, List.replicate s false), (none, none))) :: rest, none) := by
      unfold sepInnerStep
      simp only [GHAInstance.toRaw_eq]
      have hsn0 : sub.1.1.length ≠ 0 := Nat.ne_of_gt hs_pos
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero,
        List.drop_succ_cons, List.drop_zero, hsn0, decide_false, decide_true]
      change (rawFindBalancedSplit x.numAgents x.adjBits A_sub S).elim _ _ = _
      rw [hsplit_eq, Option.elim_some]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [show pSteps = ((∑ r ∈ Finset.range k₀, s ^ r) + t₀) + 1 by rfl,
        Function.iterate_succ_apply', Nat.add_comm (∑ _ ∈ _, _), Function.iterate_add_apply,
        ho_end, hw_end, hmatch_step]
    · by_cases hj1 : j < ∑ r ∈ Finset.range k₀, s ^ r
      · exact ho_mid j hj1
      · set j' := j - ∑ r ∈ Finset.range k₀, s ^ r
        have hj_eq : j = j' + ∑ r ∈ Finset.range k₀, s ^ r := by omega
        rw [hj_eq, Function.iterate_add_apply, ho_end]
        have hsum_pos_of_ne : ∀ r, r ≠ 0 → 1 ≤ ∑ i ∈ Finset.range r, s ^ i := by
          intro r hr
          cases r with
          | zero => exact absurd rfl hr
          | succ r' => rw [Finset.sum_range_succ']; simp
        by_cases hj2 : j' < t₀
        · obtain ⟨hl, hb, h0, hp⟩ := hw_mid j' hj2
          refine ⟨hl, hb, fun hj0 => ?_, fun hjp => ?_⟩
          · have hk0 : k₀ = 0 := by
              by_contra hne
              have := hsum_pos_of_ne k₀ hne
              omega
            rw [h0 (by omega)]; simp only [hk0, ↓reduceIte]
          · by_cases hj'0 : j' = 0
            · have hk_pos : k₀ ≠ 0 := by
                intro hk0; rw [hk0] at hj_eq; simp at hj_eq; omega
              rw [h0 hj'0]; simp only [hk_pos, ↓reduceIte]
            · exact hp (by omega)
        · have hj'_eq : j' = t₀ := by omega
          rw [hj'_eq, hw_end]
          refine ⟨by simp, fun fr hfr => ?_, fun hj0 => ?_, fun hjp => ?_⟩
          · simp only [List.mem_cons] at hfr
            rcases hfr with rfl | hrest
            · exact Or.inr (hframe0_B k₀ hk₀_le_s t₀ ht₀_lt)
            · exact Or.inl hrest
          · have hk0 : k₀ = 0 := by
              by_contra hne
              have := hsum_pos_of_ne k₀ hne
              omega
            have hsum0 : ∑ r ∈ Finset.range k₀, s ^ r = 0 := by rw [hk0]; simp
            have ht0 : t₀ = 0 := by omega
            simp [ht0, hk0]
          · dsimp only
            split_ifs with h1 h2
            · have hsum0 : ∑ r ∈ Finset.range k₀, s ^ r = 0 := by rw [h2]; simp
              omega
            · rfl
            · rfl

/-! ## Main Inductive Simulation, Correctness, and Step-Bound Theorem -/

/-- **Main Explicit-Stack DFS Simulation & Correctness Theorem for Algorithm 3**:
For every valid subproblem `sub`, `sepInnerStep` terminates in `steps ≥ 1` steps returning `out`
such that:
1. If `out = some ((e, h), alloc)`, then `alloc` is **OHAANR-H**-optimal for `sub` (`IsSubOptimal`),
   with exact values `(e, h)`.
2. If `out = none`, then `sub` has NO valid feasible sub-allocation.
3. Every intermediate stack has height `≤ rest.length + sepDepth sub.1.1.length + 1`, with all
   pushed frames satisfying `FrameBounded` and all returned values satisfying `ResBounded`.
4. Whenever `GClass` is `f`-balanced-separable with `Monotone f` and `GClass x.graph`,
   `steps ≤ sepStepBound f sub.1.1.length`. -/
theorem sepInner_spec (x : GHAInstance) (sub : SubInst) (hsub : ValidSubInst x sub) :
    ∃ (steps : ℕ) (out : Option SepRes),
      1 ≤ steps ∧
      ResBounded x.numAgents x.numHouses out ∧
      (match out with
       | some ((e, h), alloc) =>
           IsSubOptimal x sub alloc ∧
           e = rawSubAnnotatedEnvy x.toRaw sub alloc ∧
           h = rawSubHappy x.toRaw sub alloc
       | none => ¬ ∃ alloc, ValidSubAlloc x sub alloc) ∧
      (∀ (GClass : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (f : ℕ → ℕ),
        IsBalancedSeparable GClass f → Monotone f → GClass x.graph →
        steps ≤ sepStepBound f sub.1.1.length) ∧
      ∀ (rest : List SepFrame) (ret₀ : Option SepRes),
        (sepInnerStep x.toRaw)^[steps] (mkSepFrame sub :: rest, ret₀) = (rest, out) ∧
        ∀ j < steps,
          let stj := (sepInnerStep x.toRaw)^[j] (mkSepFrame sub :: rest, ret₀)
          stj.1 ≠ [] ∧
          stj.1.length ≤ rest.length + sepDepth sub.1.1.length + 1 ∧
          (∀ fr ∈ stj.1, fr ∈ rest ∨ FrameBounded x.numAgents x.numHouses fr) ∧
          (j = 0 → stj.2 = ret₀) ∧
          (0 < j → ResBounded x.numAgents x.numHouses stj.2) := by
  generalize hs_def : sub.1.1.length = s
  induction s using Nat.strong_induction_on generalizing sub with
  | _ s ih =>
    cases s with
    | zero =>
      -- Base case `A_sub = []`: pops in 1 step with `some ((0, 0), replicate n 0)`.
      have hA_nil : sub.1.1 = [] := List.eq_nil_of_length_eq_zero hs_def
      have hval0 : ValidSubAlloc x sub (List.replicate x.numAgents 0) :=
        ⟨by simp, by simp [hA_nil], by simp [hA_nil], by simp [hA_nil]⟩
      have henvy0 : ∀ al, rawSubAnnotatedEnvy x.toRaw sub al = 0 := fun _ => by
        simp [rawSubAnnotatedEnvy_eq, hA_nil]
      have hhappy0 : ∀ al, rawSubHappy x.toRaw sub al = 0 := fun _ => by
        simp [rawSubHappy_eq, hA_nil]
      refine ⟨1, some ((0, 0), List.replicate x.numAgents 0), le_rfl,
        ⟨Nat.zero_le _, Nat.zero_le _, by simp, fun v hv => by
          rw [List.mem_replicate] at hv; omega⟩,
        ⟨⟨hval0, fun al _ => ⟨by simp [henvy0], fun _ => by simp [hhappy0]⟩⟩,
          (henvy0 _).symm, (hhappy0 _).symm⟩,
        fun _ f _ _ _ => by simp [sepStepBound_zero], fun rest ret₀ => ⟨?_, fun j hj => ?_⟩⟩
      · simp only [Function.iterate_one]
        unfold sepInnerStep
        simp [mkSepFrame, hA_nil, GHAInstance.toRaw_eq]
      · have hj0 : j = 0 := by omega
        subst hj0
        refine ⟨by simp, by simp [sepDepth_zero], fun fr hfr => ?_, fun _ => rfl, fun h => by omega⟩
        simp only [Function.iterate_zero, id_eq, List.mem_cons] at hfr
        rcases hfr with rfl | hrest
        · exact Or.inr (frameBounded_mkSepFrame hsub)
        · exact Or.inl hrest
    | succ s' =>
      set s := s' + 1
      have hs_pos : 0 < sub.1.1.length := by omega
      -- Run Phase 0 to obtain `(S, A₁, A₂)`.
      obtain ⟨pSteps, k₀, t₀, S, A₁, A₂, hp_pos, hk₀_le_s, ht₀_lt, hS_eq, hsplit_eq, hS_le_k₀,
        hpSteps_eq, hp_bound, hp_sim⟩ := sepPhase0_spec hsub hs_pos
      have hSnod : S.Nodup := hS_eq ▸ sepExtractS_nodup hsub.2.1 k₀ _
      have hSsub : ∀ a ∈ S, a ∈ sub.1.1 := hS_eq ▸ sepExtractS_sub sub.1.1 k₀ _
      obtain ⟨hA1nod, hA2nod, hA1sub, hA2sub, hdisj12, hpart, hbal1, hbal2, hnoedge⟩ :=
        rawFindBalancedSplit_sound x sub.1.1 S A₁ A₂ hsub.2.2.1 hsub.2.1 hsplit_eq
      have hA1_le_23 : A₁.length ≤ (2 * s) / 3 := by omega
      have hA2_le_23 : A₂.length ≤ (2 * s) / 3 := by omega
      have hA1_lt_s : A₁.length < s := by omega
      have hA2_lt_s : A₂.length < s := by omega
      have hA12_sum : S.length + A₁.length + A₂.length = s := by
        have hdisjS1 : Disjoint S.toFinset A₁.toFinset := Finset.disjoint_left.mpr fun a haS ha1 =>
          (hA1sub a (List.mem_toFinset.mp ha1)).2 (List.mem_toFinset.mp haS)
        have hdisjS1_2 : Disjoint (S.toFinset ∪ A₁.toFinset) A₂.toFinset :=
          Finset.disjoint_left.mpr fun a ha ha2 => by
            rcases Finset.mem_union.mp ha with haS | ha1
            · exact (hA2sub a (List.mem_toFinset.mp ha2)).2 (List.mem_toFinset.mp haS)
            · exact hdisj12 a (List.mem_toFinset.mp ha1) (List.mem_toFinset.mp ha2)
        have hunion : S.toFinset ∪ A₁.toFinset ∪ A₂.toFinset = sub.1.1.toFinset := by
          ext a
          simp only [Finset.mem_union, List.mem_toFinset]
          exact ⟨fun h => h.elim (fun h1 => h1.elim (hSsub a) (fun h2 => (hA1sub a h2).1))
            (fun h2 => (hA2sub a h2).1),
            fun ha => by
              rcases hpart a ha with h1 | h2 | h3
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr h2)
              · exact Or.inr h3⟩
        rw [← hs_def, ← List.toFinset_card_of_nodup hsub.2.1, ← hunion,
          Finset.card_union_of_disjoint hdisjS1_2, Finset.card_union_of_disjoint hdisjS1,
          List.toFinset_card_of_nodup hSnod, List.toFinset_card_of_nodup hA1nod,
          List.toFinset_card_of_nodup hA2nod]
      set k := S.length
      set N := s ^ k * 2 ^ s
      have hN_pos : 0 < N := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.two_pow_pos s)
      have hmkB := frameBounded_mkSepFrame hsub
      -- Helper: FrameBounded for Phase 1–3 frames of this call.
      have hfr13_B : ∀ (ph : ℕ) (hph : ph ≤ 3) (t : ℕ) (ht : t < N) (best r1 : Option SepRes),
          ResBounded x.numAgents x.numHouses best → ResBounded x.numAgents x.numHouses r1 →
          FrameBounded x.numAgents x.numHouses
            (((ph, sub), ((k₀, digitsOfNat s k₀ t₀), (S, (A₁, A₂)))),
              (sepPairOfNat s k s t, (best, r1))) := by
        intro ph hph t _ best r1 hb hr1
        have hAl_n : s ≤ x.numAgents := hs_def ▸ hmkB.2.1
        unfold FrameBounded; dsimp only
        refine ⟨hph, hmkB.2.1, hmkB.2.2.1, hmkB.2.2.2.1, hmkB.2.2.2.2.1,
          hmkB.2.2.2.2.2.1, hmkB.2.2.2.2.2.2.1, by omega,
          by rw [length_digitsOfNat]; omega,
          fun d hd => by have := lt_of_mem_digitsOfNat (by omega) hd; omega,
          by omega, fun a ha => (hsub.2.2.1 a (hSsub a ha)).le,
          by omega, fun a ha => (hsub.2.2.1 a (hA1sub a ha).1).le,
          by omega, fun a ha => (hsub.2.2.1 a (hA2sub a ha).1).le,
          by simp [sepPairOfNat_eq, length_digitsOfNat]; omega,
          fun d hd => by
            simp only [sepPairOfNat_eq] at hd
            have := lt_of_mem_digitsOfNat (by omega) hd; omega,
          by simp [sepPairOfNat_eq, length_bitsOfNat]; omega, hb, hr1⟩
      -- Helper: for each branch `t < N`, get its single-branch step count & result via `ih`!
      let sepData : (ℕ × List ℕ) × (List ℕ × (List ℕ × List ℕ)) :=
        ((k₀, digitsOfNat s k₀ t₀), (S, (A₁, A₂)))
      -- Prove branch-by-branch execution from `t = 0` to `t = N`!
      have hbranch_one : ∀ (t : ℕ) (ht : t < N) (best : Option SepRes),
          AccSound x sub best → ResBounded x.numAgents x.numHouses best →
          ∃ (bSteps : ℕ) (best' : Option SepRes),
            1 ≤ bSteps ∧
            AccSound x sub best' ∧ ResBounded x.numAgents x.numHouses best' ∧
            -- Monotonicity wrt `best`:
            (∀ ec hc ac, best = some ((ec, hc), ac) →
              ∃ e' h' a', best' = some ((e', h'), a') ∧ e' ≤ ec ∧ (e' = ec → hc ≤ h')) ∧
            -- Coverage of valid branch `t`:
            (sepBranchValid x.toRaw sub S A₁ (sepPairOfNat s k s t).1
                (sepPairOfNat s k s t).2 = true →
             (∃ a1, ValidSubAlloc x
                (sepBuildChildren x.toRaw sub S A₁ A₂ (sepPairOfNat s k s t).1
                  (sepPairOfNat s k s t).2).1 a1) →
             (∃ a2, ValidSubAlloc x
                (sepBuildChildren x.toRaw sub S A₁ A₂ (sepPairOfNat s k s t).1
                  (sepPairOfNat s k s t).2).2 a2) →
             ∃ a1 a2,
               IsSubOptimal x
                 (sepBuildChildren x.toRaw sub S A₁ A₂ (sepPairOfNat s k s t).1
                   (sepPairOfNat s k s t).2).1 a1 ∧
               IsSubOptimal x
                 (sepBuildChildren x.toRaw sub S A₁ A₂ (sepPairOfNat s k s t).1
                   (sepPairOfNat s k s t).2).2 a2 ∧
               ∃ e' h' a', best' = some ((e', h'), a') ∧
                 e' ≤ rawSubAnnotatedEnvy x.toRaw sub
                   (sepMergeAlloc x.numAgents S A₁ sub.1.2 (sepPairOfNat s k s t).1 a1 a2) ∧
                 (e' = rawSubAnnotatedEnvy x.toRaw sub
                     (sepMergeAlloc x.numAgents S A₁ sub.1.2 (sepPairOfNat s k s t).1 a1 a2) →
                   rawSubHappy x.toRaw sub
                     (sepMergeAlloc x.numAgents S A₁ sub.1.2 (sepPairOfNat s k s t).1 a1 a2) ≤
                     h')) ∧
            -- Step bound per branch:
            (∀ (GClass : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (f : ℕ → ℕ),
              IsBalancedSeparable GClass f → Monotone f → GClass x.graph →
              bSteps ≤ 4 + 2 * sepStepBound f ((2 * s) / 3)) ∧
            -- Execution semantics:
            ∀ (rest : List SepFrame) (ret : Option SepRes),
              (sepInnerStep x.toRaw)^[bSteps]
                ((((1, sub), sepData), (sepPairOfNat s k s t, (best, none))) :: rest, ret) =
                (if t + 1 < N then
                  ((((1, sub), sepData), (sepPairOfNat s k s (t + 1), (best', none))) :: rest, none)
                else (rest, best')) ∧
              ∀ j < bSteps,
                let stj := (sepInnerStep x.toRaw)^[j]
                  ((((1, sub), sepData), (sepPairOfNat s k s t, (best, none))) :: rest, ret)
                stj.1 ≠ [] ∧
                stj.1.length ≤ rest.length + sepDepth s + 1 ∧
                (∀ fr ∈ stj.1, fr ∈ rest ∨ FrameBounded x.numAgents x.numHouses fr) ∧
                (j = 0 → stj.2 = ret) ∧
                (0 < j → ResBounded x.numAgents x.numHouses stj.2) := by
        intro t ht best hbestS hbestB
        set p := sepPairOfNat s k s t
        have hadv : ∀ (fr_t : SepFrame) (bOut : Option SepRes) (rest : List SepFrame),
            fr_t.1.1.2 = sub → fr_t.1.2 = sepData → fr_t.2.1 = p →
            sepAdvanceBranch fr_t rest bOut =
              if t + 1 < N then
                ((((1, sub), sepData), (sepPairOfNat s k s (t + 1), (bOut, none))) :: rest, none)
              else (rest, bOut) := by
          intro fr_t bOut rest h1 h2 h3
          unfold sepAdvanceBranch
          dsimp only
          rw [h1, h2, h3, hs_def]
          by_cases hlt : t + 1 < N
          · rw [nextVcPair_sepPairOfNat_of_lt (by omega) hlt, Option.elim_some]
            simp only [hlt, ↓reduceIte]
          · have hteq : t = N - 1 := by omega
            have hp_eq : p = sepPairOfNat s k s (N - 1) := by rw [← hteq]
            rw [hp_eq, nextVcPair_sepPairOfNat_last (by omega), Option.elim_none]
            simp only [hlt, ↓reduceIte]
        by_cases hbr : sepBranchValid x.toRaw sub S A₁ p.1 p.2 = true
        · -- Valid branch! Recurse on child 1 and (if `some`) child 2.
          set ch := sepBuildChildren x.toRaw sub S A₁ A₂ p.1 p.2
          obtain ⟨hch1_v, hch2_v⟩ := sepBuildChildren_valid hsub hSnod hSsub hA1nod hA2nod
            hA1sub hA2sub (hs_def.symm ▸ hA12_sum) hbr
          obtain ⟨st1, out1, hst1_pos, hout1_B, hout1_opt, hst1_bnd, hst1_sim⟩ :=
            ih A₁.length hA1_lt_s ch.1 hch1_v rfl
          have hd1 : sepDepth A₁.length + 1 ≤ sepDepth s := by
            change sepDepth A₁.length + 1 ≤ sepDepth (s' + 1)
            rw [sepDepth_succ]
            exact Nat.add_le_add_right (sepDepth_mono hA1_le_23) 1
          have hd2 : sepDepth A₂.length + 1 ≤ sepDepth s := by
            change sepDepth A₂.length + 1 ≤ sepDepth (s' + 1)
            rw [sepDepth_succ]
            exact Nat.add_le_add_right (sepDepth_mono hA2_le_23) 1
          cases hout1_eq : out1 with
          | none =>
            -- Child 1 infeasible: `1 + st1 + 1` steps, `best' = best`.
            rw [hout1_eq] at hout1_opt hst1_sim
            refine ⟨st1 + 2, best, by omega, hbestS, hbestB,
              fun ec hc ac h => ⟨ec, hc, ac, h, le_rfl, fun _ => le_rfl⟩,
              fun _ hex1 _ => absurd hex1 hout1_opt,
              fun GClass f hsep hmf hGx => by
                have h1 := hst1_bnd GClass f hsep hmf hGx
                have h2 : sepStepBound f A₁.length ≤ sepStepBound f ((2 * s) / 3) :=
                  sepStepBound_mono f hmf hA1_le_23
                omega,
              fun rest ret => ?_⟩
            set fr1 : SepFrame := (((1, sub), sepData), (p, (best, none)))
            set fr2 : SepFrame := (((2, sub), sepData), (p, (best, none)))
            have hstep1 : sepInnerStep x.toRaw (fr1 :: rest, ret) =
                (mkSepFrame ch.1 :: fr2 :: rest, none) := by
              unfold sepInnerStep
              simp only [fr1, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, hs_def,
                show s ≠ 0 by omega, decide_false, show (1 : ℕ) ≠ 0 by omega, decide_true,
                sepData, hbr]
              rfl
            obtain ⟨h1_end, h1_mid⟩ := hst1_sim (fr2 :: rest) none
            have hstep2 : sepInnerStep x.toRaw (fr2 :: rest, none) =
                if t + 1 < N then
                  ((((1, sub), sepData), (sepPairOfNat s k s (t + 1), (best, none))) :: rest, none)
                else (rest, best) := by
              unfold sepInnerStep
              simp only [fr2, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, hs_def,
                show s ≠ 0 by omega, decide_false, show (2 : ℕ) ≠ 0 by omega,
                show (2 : ℕ) ≠ 1 by omega, decide_true, Option.elim_none]
              exact hadv fr2 best rest rfl rfl rfl
            refine ⟨?_, fun j hj => ?_⟩
            · rw [show st1 + 2 = (st1 + 1) + 1 by omega, Function.iterate_succ_apply',
                Function.iterate_succ_apply, hstep1, h1_end, hstep2]
            · by_cases hj0 : j = 0
              · subst hj0
                refine ⟨by simp, by simp, fun fr hfr => ?_, fun _ => rfl, fun h => by omega⟩
                simp only [Function.iterate_zero, id_eq, List.mem_cons] at hfr
                rcases hfr with rfl | hrest
                · exact Or.inr (hfr13_B 1 (by omega) t ht best none hbestB trivial)
                · exact Or.inl hrest
              · by_cases hj1 : j - 1 < st1
                · rw [show j = (j - 1) + 1 by omega, Function.iterate_succ_apply, hstep1]
                  obtain ⟨hne, hlen, hfb, h0, hp⟩ := h1_mid (j - 1) hj1
                  refine ⟨hne, by simp only [List.length_cons] at hlen; omega, fun fr hfr => ?_,
                    fun h => by omega, fun _ => ?_⟩
                  · rcases hfb fr hfr with hmem | hB
                    · simp only [List.mem_cons] at hmem
                      rcases hmem with rfl | hrest
                      · exact Or.inr (hfr13_B 2 (by omega) t ht best none hbestB trivial)
                      · exact Or.inl hrest
                    · exact Or.inr hB
                  · by_cases hjm : j - 1 = 0
                    · rw [h0 hjm]; trivial
                    · exact hp (by omega)
                · have hjeq : j = st1 + 1 := by omega
                  rw [hjeq, Function.iterate_succ_apply, hstep1, h1_end]
                  refine ⟨by simp, by simp, fun fr hfr => ?_, fun h => by omega, fun _ => trivial⟩
                  simp only [List.mem_cons] at hfr
                  rcases hfr with rfl | hrest
                  · exact Or.inr (hfr13_B 2 (by omega) t ht best none hbestB trivial)
                  · exact Or.inl hrest
          | some r1 =>
            -- Child 1 returned `some r1`: recurse on child 2!
            rw [hout1_eq] at hout1_B hout1_opt hst1_sim
            obtain ⟨st2, out2, hst2_pos, hout2_B, hout2_opt, hst2_bnd, hst2_sim⟩ :=
              ih A₂.length hA2_lt_s ch.2 hch2_v rfl
            let best' : Option SepRes := out2.elim best fun r2 =>
              let al := sepMergeAlloc x.numAgents S A₁ sub.1.2 p.1 r1.2 r2.2
              betterOHHAAN best
                (some ((rawSubAnnotatedEnvy x.toRaw sub al, rawSubHappy x.toRaw sub al), al))
            have hbest'_SR : AccSound x sub best' ∧ ResBounded x.numAgents x.numHouses best' := by
              cases hout2_eq : out2 with
              | none => simp only [best', hout2_eq, Option.elim_none]; exact ⟨hbestS, hbestB⟩
              | some r2 =>
                rw [hout2_eq] at hout2_opt hout2_B
                rcases r1 with ⟨⟨e1, h1⟩, al1⟩
                rcases r2 with ⟨⟨e2, h2⟩, al2⟩
                simp only [best', hout2_eq, Option.elim_some]
                have hmv := sepMergeAlloc_valid hsub hSnod hSsub hA1sub hA2sub hdisj12 hpart hbr
                  hout1_opt.1.1 hout2_opt.1.1
                have hcS : AccSound x sub (some ((rawSubAnnotatedEnvy x.toRaw sub
                    (sepMergeAlloc x.numAgents S A₁ sub.1.2 p.1 al1 al2),
                    rawSubHappy x.toRaw sub (sepMergeAlloc x.numAgents S A₁ sub.1.2 p.1 al1 al2)),
                    sepMergeAlloc x.numAgents S A₁ sub.1.2 p.1 al1 al2)) := ⟨hmv, rfl, rfl⟩
                have hcB : ResBounded x.numAgents x.numHouses
                    (some ((rawSubAnnotatedEnvy x.toRaw sub
                      (sepMergeAlloc x.numAgents S A₁ sub.1.2 p.1 al1 al2),
                      rawSubHappy x.toRaw sub (sepMergeAlloc x.numAgents S A₁ sub.1.2 p.1 al1 al2)),
                      sepMergeAlloc x.numAgents S A₁ sub.1.2 p.1 al1 al2)) := by
                  refine resBounded_of_accSound hsub hcS fun _ hq v hv => ?_
                  injection hq with hq; subst hq
                  simp only [sepMergeAlloc_eq, List.mem_map, List.mem_range] at hv
                  obtain ⟨a, halt, rfl⟩ := hv
                  split_ifs with h1 h2
                  · obtain ⟨idx, hidx_m, hidx_eq⟩ := List.any_eq_true.mp h1
                    have hidx : idx < S.length := List.mem_range.mp hidx_m
                    have hfilt_ne : ((List.range S.length).filter fun i =>
                        decide (S.getD i 0 = a)) ≠ [] :=
                      List.ne_nil_of_mem (List.mem_filter.mpr ⟨hidx_m, hidx_eq⟩)
                    have h0_mem : ((List.range S.length).filter fun i =>
                        decide (S.getD i 0 = a)).getD 0 0 ∈
                        (List.range S.length).filter fun i => decide (S.getD i 0 = a) := by
                      rw [list_getD_eq_getElem _ 0 (List.length_pos_iff_ne_nil.mpr hfilt_ne)]
                      exact List.getElem_mem _
                    have h0_lt : ((List.range S.length).filter fun i =>
                        decide (S.getD i 0 = a)).getD 0 0 < S.length :=
                      List.mem_range.mp (List.mem_filter.mp h0_mem).1
                    have hbr' := hbr
                    rw [sepBranchValid_eq] at hbr'
                    simp only [GHAInstance.toRaw_eq] at hbr'
                    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range,
                      decide_eq_true_eq] at hbr'
                    have hhslt := (hbr'.1.1 _ h0_lt).1
                    rw [list_getD_eq_getElem sub.1.2 0 hhslt]
                    exact (hsub.2.2.2.2.1 _ (List.getElem_mem hhslt)).le
                  · by_cases ha_lt : a < al1.length
                    · rw [list_getD_eq_getElem al1 0 ha_lt]
                      exact hout1_B.2.2.2 _ (List.getElem_mem ha_lt)
                    · simp [List.getD, show ¬ a < al1.length by omega]
                  · by_cases ha_lt : a < al2.length
                    · rw [list_getD_eq_getElem al2 0 ha_lt]
                      exact hout2_B.2.2.2 _ (List.getElem_mem ha_lt)
                    · simp [List.getD, show ¬ a < al2.length by omega]
                exact ⟨betterOHHAAN_accSound hbestS hcS, betterOHHAAN_resBounded hbestB hcB⟩
            refine ⟨st1 + st2 + 3, best', by omega, hbest'_SR.1, hbest'_SR.2, ?_, ?_, ?_, ?_⟩
            · intro ec hc ac hbe
              cases hout2_eq : out2 with
              | none =>
                simp only [best', hout2_eq, Option.elim_none]
                exact ⟨ec, hc, ac, hbe, le_rfl, fun _ => le_rfl⟩
              | some r2 =>
                simp only [best', hout2_eq, Option.elim_some]
                exact betterOHHAAN_monotone_cur hbe
            · intro _ _ hex2
              cases hout2_eq : out2 with
              | none =>
                rw [hout2_eq] at hout2_opt
                exact absurd hex2 hout2_opt
              | some r2 =>
                rw [hout2_eq] at hout2_opt
                rcases r1 with ⟨⟨e1, h1⟩, al1⟩
                rcases r2 with ⟨⟨e2, h2⟩, al2⟩
                refine ⟨al1, al2, hout1_opt.1, hout2_opt.1, ?_⟩
                simp only [best', hout2_eq, Option.elim_some]
                exact betterOHHAAN_dominates_cand
            · intro GClass f hsep hmf hGx
              have h1 := hst1_bnd GClass f hsep hmf hGx
              have h2 := hst2_bnd GClass f hsep hmf hGx
              have hm1 : sepStepBound f A₁.length ≤ sepStepBound f ((2 * s) / 3) :=
                sepStepBound_mono f hmf hA1_le_23
              have hm2 : sepStepBound f A₂.length ≤ sepStepBound f ((2 * s) / 3) :=
                sepStepBound_mono f hmf hA2_le_23
              omega
            · intro rest ret
              set fr1 : SepFrame := (((1, sub), sepData), (p, (best, none)))
              set fr2 : SepFrame := (((2, sub), sepData), (p, (best, none)))
              set fr3 : SepFrame := (((3, sub), sepData), (p, (best, some r1)))
              have hstep1 : sepInnerStep x.toRaw (fr1 :: rest, ret) =
                  (mkSepFrame ch.1 :: fr2 :: rest, none) := by
                unfold sepInnerStep
                simp only [fr1, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                  List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, hs_def,
                  show s ≠ 0 by omega, decide_false, show (1 : ℕ) ≠ 0 by omega, decide_true,
                  sepData, hbr]
                rfl
              obtain ⟨h1_end, h1_mid⟩ := hst1_sim (fr2 :: rest) none
              have hstep2 : sepInnerStep x.toRaw (fr2 :: rest, some r1) =
                  (mkSepFrame ch.2 :: fr3 :: rest, none) := by
                unfold sepInnerStep
                simp only [fr2, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                  List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, hs_def,
                  show s ≠ 0 by omega, decide_false, show (2 : ℕ) ≠ 0 by omega,
                  show (2 : ℕ) ≠ 1 by omega, decide_true, Option.elim_some, sepData]
                rfl
              obtain ⟨h2_end, h2_mid⟩ := hst2_sim (fr3 :: rest) none
              have hstep3 : sepInnerStep x.toRaw (fr3 :: rest, out2) =
                  if t + 1 < N then
                    ((((1, sub), sepData), (sepPairOfNat s k s (t + 1), (best', none))) :: rest,
                      none)
                  else (rest, best') := by
                unfold sepInnerStep
                simp only [GHAInstance.toRaw_eq]
                simp only [fr3, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                  List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, hs_def,
                  show s ≠ 0 by omega, decide_false, show (3 : ℕ) ≠ 0 by omega,
                  show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega]
                have hbe : out2.elim best (fun r2 => (some r1).elim best fun r1' =>
                    let al := sepMergeAlloc x.numAgents S A₁ sub.1.2 p.1 r1'.2 r2.2
                    betterOHHAAN best (some ((rawSubAnnotatedEnvy x.toRaw sub al,
                      rawSubHappy x.toRaw sub al), al))) = best' := by
                  cases out2 <;> rfl
                change sepAdvanceBranch fr3 rest (out2.elim best (fun r2 =>
                  (some r1).elim best fun r1' =>
                    let al := sepMergeAlloc x.numAgents S A₁ sub.1.2 p.1 r1'.2 r2.2
                    betterOHHAAN best (some ((rawSubAnnotatedEnvy x.toRaw sub al,
                      rawSubHappy x.toRaw sub al), al)))) = _
                rw [hbe]
                exact hadv fr3 best' rest rfl rfl rfl
              have hmid_ch1 : (sepInnerStep x.toRaw)^[st1 + 1] (fr1 :: rest, ret) =
                  (fr2 :: rest, some r1) := by
                rw [Function.iterate_succ_apply, hstep1, h1_end]
              have hmid_ch2_start : (sepInnerStep x.toRaw)^[st1 + 2] (fr1 :: rest, ret) =
                  (mkSepFrame ch.2 :: fr3 :: rest, none) := by
                rw [show st1 + 2 = (st1 + 1) + 1 by omega, Function.iterate_succ_apply',
                  hmid_ch1, hstep2]
              have hmid_ch2_end : (sepInnerStep x.toRaw)^[st1 + st2 + 2] (fr1 :: rest, ret) =
                  (fr3 :: rest, out2) := by
                rw [show st1 + st2 + 2 = st2 + (st1 + 2) by omega, Function.iterate_add_apply,
                  hmid_ch2_start, h2_end]
              refine ⟨?_, fun j hj => ?_⟩
              · rw [show st1 + st2 + 3 = (st1 + st2 + 2) + 1 by omega,
                  Function.iterate_succ_apply', hmid_ch2_end, hstep3]
              · by_cases hj0 : j = 0
                · subst hj0
                  refine ⟨by simp, by simp, fun fr hfr => ?_, fun _ => rfl, fun h => by omega⟩
                  simp only [Function.iterate_zero, id_eq, List.mem_cons] at hfr
                  rcases hfr with rfl | hrest
                  · exact Or.inr (hfr13_B 1 (by omega) t ht best none hbestB trivial)
                  · exact Or.inl hrest
                · by_cases hj1 : j < st1 + 1
                  · rw [show j = (j - 1) + 1 by omega, Function.iterate_succ_apply, hstep1]
                    obtain ⟨hne, hlen, hfb, h0, hp⟩ := h1_mid (j - 1) (by omega)
                    refine ⟨hne, by simp only [List.length_cons] at hlen; omega, fun fr hfr => ?_,
                      fun h => by omega, fun _ => ?_⟩
                    · rcases hfb fr hfr with hmem | hB
                      · simp only [List.mem_cons] at hmem
                        rcases hmem with rfl | hrest
                        · exact Or.inr (hfr13_B 2 (by omega) t ht best none hbestB trivial)
                        · exact Or.inl hrest
                      · exact Or.inr hB
                    · by_cases hjm : j - 1 = 0
                      · rw [h0 hjm]; trivial
                      · exact hp (by omega)
                  · by_cases hj2 : j = st1 + 1
                    · rw [hj2, hmid_ch1]
                      refine ⟨by simp, by simp, fun fr hfr => ?_, fun h => by omega,
                        fun _ => hout1_B⟩
                      simp only [List.mem_cons] at hfr
                      rcases hfr with rfl | hrest
                      · exact Or.inr (hfr13_B 2 (by omega) t ht best none hbestB trivial)
                      · exact Or.inl hrest
                    · by_cases hj3 : j < st1 + st2 + 2
                      · rw [show j = (j - (st1 + 2)) + (st1 + 2) by omega,
                          Function.iterate_add_apply, hmid_ch2_start]
                        obtain ⟨hne, hlen, hfb, h0, hp⟩ := h2_mid (j - (st1 + 2)) (by omega)
                        refine ⟨hne, by simp only [List.length_cons] at hlen; omega,
                          fun fr hfr => ?_, fun h => by omega, fun _ => ?_⟩
                        · rcases hfb fr hfr with hmem | hB
                          · simp only [List.mem_cons] at hmem
                            rcases hmem with rfl | hrest
                            · exact Or.inr (hfr13_B 3 (by omega) t ht best (some r1) hbestB hout1_B)
                            · exact Or.inl hrest
                          · exact Or.inr hB
                        · by_cases hjm : j - (st1 + 2) = 0
                          · rw [h0 hjm]; trivial
                          · exact hp (by omega)
                      · have hj4 : j = st1 + st2 + 2 := by omega
                        rw [hj4, hmid_ch2_end]
                        refine ⟨by simp, by simp, fun fr hfr => ?_, fun h => by omega,
                          fun _ => hout2_B⟩
                        simp only [List.mem_cons] at hfr
                        rcases hfr with rfl | hrest
                        · exact Or.inr (hfr13_B 3 (by omega) t ht best (some r1) hbestB hout1_B)
                        · exact Or.inl hrest
        · -- Invalid branch: 1 step advancing to `t + 1` or popping `best`.
          have hbr_f : sepBranchValid x.toRaw sub S A₁ p.1 p.2 = false := Bool.eq_false_iff.mpr hbr
          refine ⟨1, best, le_rfl, hbestS, hbestB,
            fun ec hc ac h => ⟨ec, hc, ac, h, le_rfl, fun _ => le_rfl⟩,
            fun h _ _ => absurd h hbr,
            fun _ _ _ _ _ => by omega, fun rest ret => ⟨?_, fun j hj => ?_⟩⟩
          · simp only [Function.iterate_one]
            unfold sepInnerStep
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero,
              List.drop_succ_cons, List.drop_zero, hs_def, show s ≠ 0 by omega, decide_false,
              show (1 : ℕ) ≠ 0 by omega, decide_true, sepData, hbr_f]
            exact hadv (((1, sub), sepData), (p, (best, none))) best rest rfl rfl rfl
          · have hj0 : j = 0 := by omega
            subst hj0
            refine ⟨by simp, by simp, fun fr hfr => ?_, fun _ => rfl, fun h => by omega⟩
            simp only [Function.iterate_zero, id_eq, List.mem_cons] at hfr
            rcases hfr with rfl | hrest
            · exact Or.inr (hfr13_B 1 (by omega) t ht best none hbestB trivial)
            · exact Or.inl hrest
      -- Chain `hbranch_one` across all `m ≤ N` branches!
      have hbranch_loop : ∀ m ≤ N,
          ∃ (lSteps : ℕ) (best : Option SepRes),
            (0 < m → 1 ≤ lSteps) ∧
            AccSound x sub best ∧ ResBounded x.numAgents x.numHouses best ∧
            (∀ t < m,
              sepBranchValid x.toRaw sub S A₁ (sepPairOfNat s k s t).1
                (sepPairOfNat s k s t).2 = true →
              (∃ a1, ValidSubAlloc x
                (sepBuildChildren x.toRaw sub S A₁ A₂ (sepPairOfNat s k s t).1
                  (sepPairOfNat s k s t).2).1 a1) →
              (∃ a2, ValidSubAlloc x
                (sepBuildChildren x.toRaw sub S A₁ A₂ (sepPairOfNat s k s t).1
                  (sepPairOfNat s k s t).2).2 a2) →
              ∃ a1 a2,
                IsSubOptimal x
                  (sepBuildChildren x.toRaw sub S A₁ A₂ (sepPairOfNat s k s t).1
                    (sepPairOfNat s k s t).2).1 a1 ∧
                IsSubOptimal x
                  (sepBuildChildren x.toRaw sub S A₁ A₂ (sepPairOfNat s k s t).1
                    (sepPairOfNat s k s t).2).2 a2 ∧
                ∃ e' h' a', best = some ((e', h'), a') ∧
                  e' ≤ rawSubAnnotatedEnvy x.toRaw sub
                    (sepMergeAlloc x.numAgents S A₁ sub.1.2 (sepPairOfNat s k s t).1 a1 a2) ∧
                  (e' = rawSubAnnotatedEnvy x.toRaw sub
                      (sepMergeAlloc x.numAgents S A₁ sub.1.2 (sepPairOfNat s k s t).1 a1 a2) →
                    rawSubHappy x.toRaw sub
                      (sepMergeAlloc x.numAgents S A₁ sub.1.2 (sepPairOfNat s k s t).1 a1 a2) ≤
                      h')) ∧
            (∀ (GClass : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (f : ℕ → ℕ),
              IsBalancedSeparable GClass f → Monotone f → GClass x.graph →
              lSteps ≤ m * (4 + 2 * sepStepBound f ((2 * s) / 3))) ∧
            ∀ (rest : List SepFrame),
              (sepInnerStep x.toRaw)^[lSteps]
                ((((1, sub), sepData), (sepPairOfNat s k s 0, (none, none))) :: rest, none) =
                (if m < N then
                  ((((1, sub), sepData), (sepPairOfNat s k s m, (best, none))) :: rest, none)
                else (rest, best)) ∧
              ∀ j < lSteps,
                let stj := (sepInnerStep x.toRaw)^[j]
                  ((((1, sub), sepData), (sepPairOfNat s k s 0, (none, none))) :: rest, none)
                stj.1 ≠ [] ∧
                stj.1.length ≤ rest.length + sepDepth s + 1 ∧
                (∀ fr ∈ stj.1, fr ∈ rest ∨ FrameBounded x.numAgents x.numHouses fr) ∧
                ResBounded x.numAgents x.numHouses stj.2 := by
        intro m
        induction m with
        | zero =>
          intro _
          exact ⟨0, none, fun h => by omega, trivial, trivial, fun _ ht => by omega,
            fun _ _ _ _ _ => by simp,
            fun rest => ⟨by simp [hN_pos], fun _ hj => by omega⟩⟩
        | succ m ihm =>
          intro hm
          obtain ⟨lSteps, best, _, hbestS, hbestB, hcov, hlbnd, hlsim⟩ := ihm (by omega)
          obtain ⟨bSteps, best', hb_pos, hbest'S, hbest'B, hmono, hcov1, hbbnd, hbsim⟩ :=
            hbranch_one m (by omega) best hbestS hbestB
          refine ⟨lSteps + bSteps, best', fun _ => by omega, hbest'S, hbest'B, ?_, ?_, ?_⟩
          · intro t ht hbr hex1 hex2
            by_cases htm : t < m
            · obtain ⟨a1, a2, ho1, ho2, e1, h1, a', hb_eq, he1, hh1⟩ := hcov t htm hbr hex1 hex2
              obtain ⟨e', h', a'', hb'_eq, he', hh'⟩ := hmono e1 h1 a' hb_eq
              exact ⟨a1, a2, ho1, ho2, e', h', a'', hb'_eq, he'.trans he1,
                fun hEq => (hh1 (by omega)).trans (hh' (by omega))⟩
            · have hteq : t = m := by omega
              subst hteq
              exact hcov1 hbr hex1 hex2
          · intro GClass f hsep hmf hGx
            have h1 := hlbnd GClass f hsep hmf hGx
            have h2 := hbbnd GClass f hsep hmf hGx
            rw [Nat.succ_mul]; omega
          · intro rest
            obtain ⟨hl_end, hl_mid⟩ := hlsim rest
            have hmN : m < N := by omega
            simp only [hmN, ↓reduceIte] at hl_end
            obtain ⟨hb_end, hb_mid⟩ := hbsim rest none
            refine ⟨?_, fun j hj => ?_⟩
            · rw [Nat.add_comm lSteps bSteps, Function.iterate_add_apply, hl_end, hb_end]
            · by_cases hj1 : j < lSteps
              · exact hl_mid j hj1
              · rw [show j = (j - lSteps) + lSteps by omega, Function.iterate_add_apply, hl_end]
                obtain ⟨hne, hlen, hfb, h0, hp⟩ := hb_mid (j - lSteps) (by omega)
                refine ⟨hne, hlen, hfb, ?_⟩
                by_cases hjm : j - lSteps = 0
                · rw [h0 hjm]; trivial
                · exact hp (by omega)
      -- Instantiate `hbranch_loop N le_rfl` and compose with Phase 0!
      obtain ⟨lSteps, out, hl_pos, houtS, houtB, hcov, hlbnd, hlsim⟩ := hbranch_loop N le_rfl
      refine ⟨pSteps + lSteps, out, by omega, houtB, ?_, ?_, ?_⟩
      · -- Correctness (`IsSubOptimal` or no valid sub-allocation).
        cases hout_eq : out with
        | none =>
          intro ⟨allocStar, hstar⟩
          obtain ⟨t, ht_lt, hbr, hsv1, hsv2, _⟩ :=
            sepBranch_exists_of_valid hsub hs_pos hSnod hA1nod hA2nod hSsub hA1sub hA2sub
              hdisj12 hpart hnoedge hstar
          rw [hs_def] at ht_lt hbr hsv1 hsv2
          obtain ⟨_, _, _, _, _, _, _, heq_some, _, _⟩ :=
            hcov t ht_lt hbr ⟨allocStar, hsv1⟩ ⟨allocStar, hsv2⟩
          rw [hout_eq] at heq_some
          simp at heq_some
        | some pOut =>
          rcases pOut with ⟨⟨eOut, hOut⟩, alOut⟩
          rw [hout_eq] at houtS
          obtain ⟨hvalOut, rfl, rfl⟩ := houtS
          refine ⟨⟨hvalOut, fun allocStar hstar => ?_⟩, rfl, rfl⟩
          obtain ⟨t, ht_lt, hbr, hsv1, hsv2, hmerge⟩ :=
            sepBranch_exists_of_valid hsub hs_pos hSnod hA1nod hA2nod hSsub hA1sub hA2sub
              hdisj12 hpart hnoedge hstar
          rw [hs_def] at ht_lt hbr hsv1 hsv2 hmerge
          obtain ⟨a1, a2, ho1, ho2, e', h', a', heq_some, he_le, hh_le⟩ :=
            hcov t ht_lt hbr ⟨allocStar, hsv1⟩ ⟨allocStar, hsv2⟩
          rw [hout_eq] at heq_some
          injection heq_some with heq_p
          injection heq_p with heq_eh _
          injection heq_eh with heq_e heq_h
          subst heq_e; subst heq_h
          obtain ⟨hm_e, hm_h⟩ := hmerge a1 a2 ho1 ho2
          dsimp only [k] at he_le hh_le
          refine ⟨he_le.trans hm_e, fun hEq => ?_⟩
          exact (hm_h (by omega)).trans (hh_le (by omega))
      · -- Total step bound `pSteps + lSteps ≤ sepStepBound f s`.
        intro GClass f hsep hmf hGx
        obtain ⟨hk₀_f, hp_le⟩ := hp_bound GClass f hsep hGx
        rw [hs_def] at hk₀_f hp_le
        have hl_le := hlbnd GClass f hsep hmf hGx
        have hk_le_f : k ≤ f s := hS_le_k₀.trans hk₀_f
        have hN_le : N ≤ s ^ f s * 2 ^ s :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hk_le_f)
        have hl_le' : lSteps ≤ s ^ f s * 2 ^ s * (4 + 2 * sepStepBound f ((2 * s) / 3)) :=
          hl_le.trans (Nat.mul_le_mul_right _ hN_le)
        change pSteps + lSteps ≤ sepStepBound f (s' + 1)
        rw [sepStepBound_succ]
        have hp_le' : pSteps ≤ 2 * (s' + 2) * (s' + 1) ^ f (s' + 1) :=
          hp_le.trans (Nat.mul_le_mul_right _ (by omega))
        exact (Nat.add_le_add hp_le' hl_le').trans (Nat.le_succ _)
      · -- Full execution composition `pSteps + lSteps`.
        intro rest ret₀
        obtain ⟨hp_end, hp_mid⟩ := hp_sim rest ret₀
        obtain ⟨hl_end, hl_mid⟩ := hlsim rest
        simp only [lt_irrefl N, ↓reduceIte] at hl_end
        have hp_end' : (sepInnerStep x.toRaw)^[pSteps] (mkSepFrame sub :: rest, ret₀) =
            ((((1, sub), sepData), (sepPairOfNat s k s 0, (none, none))) :: rest, none) := by
          simpa [sepPairOfNat_zero, sepData, hs_def] using hp_end
        refine ⟨?_, fun j hj => ?_⟩
        · rw [Nat.add_comm pSteps lSteps, Function.iterate_add_apply, hp_end', hl_end]
        · by_cases hj1 : j < pSteps
          · obtain ⟨hlen, hfb, h0, hp⟩ := hp_mid j hj1
            refine ⟨by intro hnil; simp [hnil] at hlen, by omega, hfb, h0, fun hjp => by
              rw [hp hjp]; trivial⟩
          · rw [show j = (j - pSteps) + pSteps by omega, Function.iterate_add_apply, hp_end']
            obtain ⟨hne, hlen, hfb, hrB⟩ := hl_mid (j - pSteps) (by omega)
            exact ⟨hne, hlen, hfb, fun h => by omega, fun _ => hrB⟩

end Papers.arxiv_2505_00296
