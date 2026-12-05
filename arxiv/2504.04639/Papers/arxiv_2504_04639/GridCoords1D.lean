module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.SourcesBase
public import Papers.arxiv_2504_04639.GridCompRoots
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# 1D Unary Coordinate Offset Solver (`solve1DUnary`)

This module provides `unaryOffsets` and `solve1DUnary`, computing small 1D coordinates in
polynomial time from origin, equality, and increment constraints.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM

section GridCoordSolvers1D


private def unaryOffStep (N : ℕ) (eqE incE : List (ℕ × ℕ)) (off : List (Option ℕ)) :
    List (Option ℕ) :=
  (List.range N).map fun v =>
    match off.getD v none with
    | some a => some a
    | none =>
      let fromEq := eqE.foldl (fun acc e =>
        match acc with
        | some a => some a
        | none =>
          if e.2 == v then off.getD e.1 none
          else if e.1 == v then off.getD e.2 none
          else none) none
      match fromEq with
      | some a => some a
      | none =>
        incE.foldl (fun acc e =>
          match acc with
          | some a => some a
          | none =>
            if e.2 == v then (off.getD e.1 none).map fun a => min (2 * N) (a + 1)
            else if e.1 == v then (off.getD e.2 none).map fun a => a - 1
            else none) none

private def unaryOffsets (N : ℕ) (eqE incE : List (ℕ × ℕ)) (comp : List ℕ) : List (Option ℕ) :=
  let init := (List.range N).map fun v => if comp.getD v N == v then some N else none
  (unaryOffStep N eqE incE)^[N] init

/-- Solve a 1D origin/equality/increment constraint graph in unary coordinates bounded by
`2 * N + 1`. -/
def solve1DUnary (g : Graph1D) : List ℕ :=
  let N := g.1
  let origs := g.2.1
  let eqE := g.2.2.1
  let incE := g.2.2.2
  let comp := compRoots N (eqE ++ incE)
  let off := unaryOffsets N eqE incE comp
  (List.range N).map fun v =>
    let r := comp.getD v N
    let av := (off.getD v none).getD N
    match origs.find? fun u => comp.getD u N == r with
    | some u0 => 1 + av - (off.getD u0 none).getD N
    | none =>
      let minO := (List.range N).foldl (fun acc w =>
        if comp.getD w N == r then min acc ((off.getD w none).getD N) else acc) (2 * N)
      1 + av - minO

private theorem unaryOffStep_length (N : ℕ) (eqE incE : List (ℕ × ℕ)) (off : List (Option ℕ)) :
    (unaryOffStep N eqE incE off).length = N := by
  simp [unaryOffStep]

private theorem unaryOffStep_bound (N : ℕ) (eqE incE : List (ℕ × ℕ)) (off : List (Option ℕ))
    (hoff : ∀ o ∈ off, ∀ a, o = some a → a ≤ 2 * N) :
    ∀ o ∈ unaryOffStep N eqE incE off, ∀ a, o = some a → a ≤ 2 * N := by
  have hget : ∀ k a, off.getD k none = some a → a ≤ 2 * N := by
    intro k a hk
    by_cases hlt : k < off.length
    · rw [List.getD_eq_getElem _ _ hlt] at hk; exact hoff _ (List.getElem_mem hlt) a hk
    · rw [List.getD_eq_default _ _ (by omega)] at hk; cases hk
  intro o ho a ha
  simp only [unaryOffStep, List.mem_map, List.mem_range] at ho
  obtain ⟨v, _, rfl⟩ := ho
  cases hv : off.getD v none with
  | some b =>
    simp only [hv] at ha; injection ha with h; subst h; exact hget v b hv
  | none =>
    simp only [hv] at ha
    have hfoldEq : ∀ (l : List (ℕ × ℕ)) (init : Option ℕ), (∀ b, init = some b → b ≤ 2 * N) →
        ∀ b, l.foldl (fun acc e =>
          match acc with
          | some x => some x
          | none =>
            if e.2 == v then off.getD e.1 none
            else if e.1 == v then off.getD e.2 none
            else none) init = some b → b ≤ 2 * N := by
      intro l; induction l with
      | nil => intro init hi b hb; exact hi b hb
      | cons e rest ih =>
        intro init hi
        apply ih
        cases init with
        | some x => intro b hb; exact hi b hb
        | none =>
          intro b hb
          dsimp only at hb
          split_ifs at hb
          · exact hget e.1 b hb
          · exact hget e.2 b hb
    have hfoldInc : ∀ (l : List (ℕ × ℕ)) (init : Option ℕ), (∀ b, init = some b → b ≤ 2 * N) →
        ∀ b, l.foldl (fun acc e =>
          match acc with
          | some x => some x
          | none =>
            if e.2 == v then (off.getD e.1 none).map fun x => min (2 * N) (x + 1)
            else if e.1 == v then (off.getD e.2 none).map fun x => x - 1
            else none) init = some b → b ≤ 2 * N := by
      intro l; induction l with
      | nil => intro init hi b hb; exact hi b hb
      | cons e rest ih =>
        intro init hi
        apply ih
        cases init with
        | some x => intro b hb; exact hi b hb
        | none =>
          intro b hb
          dsimp only at hb
          split_ifs at hb
          · obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp hb; omega
          · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hb
            have := hget e.2 x hx; omega
    cases hfe : eqE.foldl (fun acc e =>
        match acc with
        | some x => some x
        | none =>
          if e.2 == v then off.getD e.1 none
          else if e.1 == v then off.getD e.2 none
          else none) none with
    | some b =>
      simp only [hfe] at ha; injection ha with h; subst h
      exact hfoldEq eqE none (fun _ h => by cases h) b hfe
    | none =>
      simp only [hfe] at ha
      exact hfoldInc incE none (fun _ h => by cases h) a ha

private theorem computableInPolyTime_unaryOffsets :
    ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ =>
      unaryOffsets p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary (encPair (encList (encPair encUnary encUnary))
        (encList (encPair encUnary encUnary)))) (encList encUnary))
      (encList (encOption encUnary)) := by
  let encE := encList (encPair encUnary encUnary)
  let encPar := encPair encUnary (encPair encE encE)
  let encIn := encPair encPar (encList encUnary)
  have hinit : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ =>
      (List.range p.1.1).map fun v => if p.2.getD v p.1.1 == v then some p.1.1 else none)
      encIn (encList (encOption encUnary)) := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))) ?_
    have hbody : ComputableInPolyTime
        (fun q : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ) × ℕ =>
          if (q.1.2[q.2]?).getD q.1.1.1 == q.2 then some q.1.1.1 else none)
        (encPair encIn encUnary) (encOption encUnary) := by fun_prop
    exact hbody.of_enc_eq fun q => congrArg (encOption encUnary) <| by
      simp only [List.getD_eq_getElem?_getD]
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × List (Option ℕ) =>
        unaryOffStep q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair encPar (encList (encOption encUnary))) (encList (encOption encUnary)) := by
    dsimp only [unaryOffStep]
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))) ?_
    let encCtx := encPair (encPair encPar (encList (encOption encUnary))) encUnary
    have hEqE : ComputableInPolyTime
        (fun r : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × List (Option ℕ)) × ℕ => r.1.1.2.1)
        encCtx encE :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hIncE : ComputableInPolyTime
        (fun r : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × List (Option ℕ)) × ℕ => r.1.1.2.2)
        encCtx encE :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hoff : ComputableInPolyTime
        (fun r : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × List (Option ℕ)) × ℕ => r.1.2)
        encCtx (encList (encOption encUnary)) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hB : PolyBounded (fun r => (encCtx r).length)
        (fun r : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × List (Option ℕ)) × ℕ =>
          2 * r.1.1.1 + (encList (encOption encUnary) r.1.2).length + 2) := by
      have hp : ComputableInPolyTime
          (fun r : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × List (Option ℕ)) × ℕ =>
            2 * r.1.1.1 + (encList (encOption encUnary) r.1.2).length + 2) encCtx encUnary := by
        have hl := (ComputableInPolyTime.encoding_length (encList (encOption encUnary))).comp hoff
        fun_prop
      exact hp.polyBounded
    have hfromEq : ComputableInPolyTime
        (fun r : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × List (Option ℕ)) × ℕ =>
          r.1.1.2.1.foldl (fun acc e =>
            match acc with
            | some a => some a
            | none =>
              if e.2 == r.2 then r.1.2.getD e.1 none
              else if e.1 == r.2 then r.1.2.getD e.2 none
              else none) none) encCtx (encOption encUnary) := by
      refine ComputableInPolyTime.foldlWith (encA := encPair encUnary encUnary) (encL := encE)
        (encB := encOption encUnary) (encP := encCtx)
        ComputableInPolyTime.id' hEqE (ComputableInPolyTime.const none) ?_ hB ?_
      · have hb : ComputableInPolyTime
            (fun s : ((((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × List (Option ℕ)) × ℕ) ×
                Option ℕ) × (ℕ × ℕ) =>
              if s.1.2.isSome then s.1.2
              else if s.2.2 == s.1.1.2 then (s.1.1.1.2[s.2.1]?).getD none
              else if s.2.1 == s.1.1.2 then (s.1.1.1.2[s.2.2]?).getD none
              else none)
            (encPair (encPair encCtx (encOption encUnary)) (encPair encUnary encUnary))
            (encOption encUnary) := by fun_prop
        exact hb.of_enc_eq fun s => congrArg (encOption encUnary) <| by
          cases s.1.2 <;> simp [List.getD_eq_getElem?_getD]
      · intro r i _
        have hfl : ∀ (l : List (ℕ × ℕ)) (init : Option ℕ),
            (encOption encUnary init).length ≤ (encList (encOption encUnary) r.1.2).length + 2 →
            (encOption encUnary (l.foldl (fun acc e =>
              match acc with
              | some a => some a
              | none =>
                if e.2 == r.2 then r.1.2.getD e.1 none
                else if e.1 == r.2 then r.1.2.getD e.2 none
                else none) init)).length ≤
              (encList (encOption encUnary) r.1.2).length + 2 := by
          intro l; induction l with
          | nil => intro init h; exact h
          | cons e rest ih =>
            intro init h; apply ih
            cases init with
            | some a => exact h
            | none =>
              have hgetL : ∀ k, (encOption encUnary (r.1.2.getD k none)).length ≤
                  (encList (encOption encUnary) r.1.2).length + 2 := fun k => by
                by_cases hlt : k < r.1.2.length
                · rw [List.getD_eq_getElem _ _ hlt]
                  exact (SizedListEncoding.length_elem_le (encA := encOption encUnary)
                    (encL := encList (encOption encUnary)) _ _ (List.getElem_mem hlt)).trans
                    (by omega)
                · rw [List.getD_eq_default _ _ (by omega)]; simp
              dsimp only
              split_ifs
              · exact hgetL e.1
              · exact hgetL e.2
              · simp
        exact (hfl _ none (by simp)).trans (by omega)
    have hfromInc : ComputableInPolyTime
        (fun r : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × List (Option ℕ)) × ℕ =>
          r.1.1.2.2.foldl (fun acc e =>
            match acc with
            | some a => some a
            | none =>
              if e.2 == r.2 then (r.1.2.getD e.1 none).map fun a => min (2 * r.1.1.1) (a + 1)
              else if e.1 == r.2 then (r.1.2.getD e.2 none).map fun a => a - 1
              else none) none) encCtx (encOption encUnary) := by
      refine ComputableInPolyTime.foldlWith (encA := encPair encUnary encUnary) (encL := encE)
        (encB := encOption encUnary) (encP := encCtx)
        ComputableInPolyTime.id' hIncE (ComputableInPolyTime.const none) ?_ hB ?_
      · have hb : ComputableInPolyTime
            (fun s : ((((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × List (Option ℕ)) × ℕ) ×
                Option ℕ) × (ℕ × ℕ) =>
              if s.1.2.isSome then s.1.2
              else if s.2.2 == s.1.1.2 then
                if ((s.1.1.1.2[s.2.1]?).getD none).isSome then
                  some (min (2 * s.1.1.1.1.1) (((s.1.1.1.2[s.2.1]?).getD none).getD 0 + 1))
                else none
              else if s.2.1 == s.1.1.2 then
                if ((s.1.1.1.2[s.2.2]?).getD none).isSome then
                  some (((s.1.1.1.2[s.2.2]?).getD none).getD 0 - 1)
                else none
              else none)
            (encPair (encPair encCtx (encOption encUnary)) (encPair encUnary encUnary))
            (encOption encUnary) := by fun_prop
        exact hb.of_enc_eq fun s => congrArg (encOption encUnary) <| by
          cases s.1.2 with
          | some a => simp
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              List.getD_eq_getElem?_getD]
            by_cases h2 : (s.2.2 == s.1.1.2) = true
            · simp only [h2, ↓reduceIte]
              cases (s.1.1.1.2[s.2.1]?).getD none <;> rfl
            · simp only [h2]
              by_cases h1 : (s.2.1 == s.1.1.2) = true
              · simp only [h1, ↓reduceIte]
                cases (s.1.1.1.2[s.2.2]?).getD none <;> rfl
              · simp [h1]
      · intro r i _
        have hfl : ∀ (l : List (ℕ × ℕ)) (init : Option ℕ),
            (encOption encUnary init).length ≤
              2 * r.1.1.1 + (encList (encOption encUnary) r.1.2).length + 2 →
            (encOption encUnary (l.foldl (fun acc e =>
              match acc with
              | some a => some a
              | none =>
                if e.2 == r.2 then (r.1.2.getD e.1 none).map fun a => min (2 * r.1.1.1) (a + 1)
                else if e.1 == r.2 then (r.1.2.getD e.2 none).map fun a => a - 1
                else none) init)).length ≤
              2 * r.1.1.1 + (encList (encOption encUnary) r.1.2).length + 2 := by
          intro l; induction l with
          | nil => intro init h; exact h
          | cons e rest ih =>
            intro init h; apply ih
            cases init with
            | some a => exact h
            | none =>
              dsimp only
              split_ifs
              · cases r.1.2.getD e.1 none with
                | none => simp
                | some a => simp only [Option.map_some, encOption_some, List.length_cons,
                    encUnary_apply, List.length_replicate]; omega
              · cases hget : r.1.2.getD e.2 none with
                | none => simp
                | some a =>
                  have hlt : e.2 < r.1.2.length := by
                    by_contra hge; rw [List.getD_eq_default _ _ (by omega)] at hget; cases hget
                  rw [List.getD_eq_getElem _ _ hlt] at hget
                  have hel : (encOption encUnary (some a)).length ≤
                      (encList (encOption encUnary) r.1.2).length :=
                    hget ▸ SizedListEncoding.length_elem_le (encA := encOption encUnary)
                      (encL := encList (encOption encUnary)) _ _ (List.getElem_mem hlt)
                  simp only [Option.map_some, encOption_some, List.length_cons, encUnary_apply,
                    List.length_replicate] at hel ⊢
                  omega
              · simp
        exact hfl _ none (by simp)
    have hcur : ComputableInPolyTime
        (fun r : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × List (Option ℕ)) × ℕ =>
          (r.1.2[r.2]?).getD none) encCtx (encOption encUnary) := by fun_prop
    have hcomb : ComputableInPolyTime
        (fun r : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × List (Option ℕ)) × ℕ =>
          if ((r.1.2[r.2]?).getD none).isSome then (r.1.2[r.2]?).getD none
          else if (r.1.1.2.1.foldl (fun acc e =>
            match acc with
            | some a => some a
            | none =>
              if e.2 == r.2 then r.1.2.getD e.1 none
              else if e.1 == r.2 then r.1.2.getD e.2 none
              else none) none).isSome then
            r.1.1.2.1.foldl (fun acc e =>
              match acc with
              | some a => some a
              | none =>
                if e.2 == r.2 then r.1.2.getD e.1 none
                else if e.1 == r.2 then r.1.2.getD e.2 none
                else none) none
          else
            r.1.1.2.2.foldl (fun acc e =>
              match acc with
              | some a => some a
              | none =>
                if e.2 == r.2 then (r.1.2.getD e.1 none).map fun a => min (2 * r.1.1.1) (a + 1)
                else if e.1 == r.2 then (r.1.2.getD e.2 none).map fun a => a - 1
                else none) none) encCtx (encOption encUnary) := by fun_prop
    exact hcomb.of_enc_eq fun r => congrArg (encOption encUnary) <| by
      rw [← List.getD_eq_getElem?_getD]
      cases r.1.2.getD r.2 none with
      | some a => rfl
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        cases r.1.1.2.1.foldl _ none <;> rfl
  refine ComputableInPolyTime.iterateWith (encPar := encPar)
    (encState := encList (encOption encUnary))
    (step := fun par st => unaryOffStep par.1 par.2.1 par.2.2 st)
    (ComputableInPolyTime.fst _ _)
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    hinit hstep (bound := fun p => p.1.1 * (4 * p.1.1 + 3)) ?_ ?_
  · have hp : ComputableInPolyTime
        (fun p : (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ => p.1.1 * (4 * p.1.1 + 3))
        encIn encUnary := by fun_prop
    exact hp.polyBounded
  · intro p i _
    have hinv : ∀ j, ((unaryOffStep p.1.1 p.1.2.1 p.1.2.2)^[j]
        ((List.range p.1.1).map fun v =>
          if p.2.getD v p.1.1 == v then some p.1.1 else none)).length = p.1.1 ∧
        ∀ o ∈ (unaryOffStep p.1.1 p.1.2.1 p.1.2.2)^[j]
          ((List.range p.1.1).map fun v => if p.2.getD v p.1.1 == v then some p.1.1 else none),
          ∀ a, o = some a → a ≤ 2 * p.1.1 := by
      intro j; induction j with
      | zero =>
        refine ⟨by simp, fun o ho a ha => ?_⟩
        simp only [Function.iterate_zero_apply, List.mem_map, List.mem_range] at ho
        obtain ⟨v, _, rfl⟩ := ho
        split_ifs at ha
        · injection ha with h; omega
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨unaryOffStep_length _ _ _ _, unaryOffStep_bound _ _ _ _ ih.2⟩
    have hlen := (hinv i).1
    have hle := encList_optUnary_len_le (hinv i).2
    rw [hlen] at hle
    exact hle.trans (by nlinarith)

/-- `solve1DUnary` runs in polynomial time. -/
theorem computableInPolyTime_solve1DUnary :
    ComputableInPolyTime solve1DUnary encGraph1D (encList encUnary) := by
  change ComputableInPolyTime (fun g : Graph1D =>
    let N := g.1
    let origs := g.2.1
    let eqE := g.2.2.1
    let incE := g.2.2.2
    let comp := compRoots N (eqE ++ incE)
    let off := unaryOffsets N eqE incE comp
    (List.range N).map fun v =>
      let r := comp.getD v N
      let av := (off.getD v none).getD N
      match origs.find? fun u => comp.getD u N == r with
      | some u0 => 1 + av - (off.getD u0 none).getD N
      | none =>
        let minO := (List.range N).foldl (fun acc w =>
          if comp.getD w N == r then min acc ((off.getD w none).getD N) else acc) (2 * N)
        1 + av - minO) encGraph1D (encList encUnary)
  have hcomp : ComputableInPolyTime
      (fun g : Graph1D => compRoots g.1 (g.2.2.1 ++ g.2.2.2)) encGraph1D (encList encUnary) := by
    have ha : ComputableInPolyTime (fun g : Graph1D => (g.1, g.2.2.1 ++ g.2.2.2))
        encGraph1D (encPair encUnary (encList (encPair encUnary encUnary))) := by fun_prop
    exact computableInPolyTime_compRoots.comp ha
  have hoff : ComputableInPolyTime
      (fun g : Graph1D => unaryOffsets g.1 g.2.2.1 g.2.2.2 (compRoots g.1 (g.2.2.1 ++ g.2.2.2)))
      encGraph1D (encList (encOption encUnary)) :=
    computableInPolyTime_unaryOffsets.comp
      (((ComputableInPolyTime.fst _ _).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).prod hcomp)
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _)) ?_
  let encCtx := encPair encGraph1D encUnary
  have hN : ComputableInPolyTime (fun p : Graph1D × ℕ => p.1.1) encCtx encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hv : ComputableInPolyTime (fun p : Graph1D × ℕ => p.2) encCtx encUnary :=
    ComputableInPolyTime.snd _ _
  have hcompC : ComputableInPolyTime
      (fun p : Graph1D × ℕ => compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2))
      encCtx (encList encUnary) := hcomp.comp (ComputableInPolyTime.fst _ _)
  have hoffC : ComputableInPolyTime
      (fun p : Graph1D × ℕ =>
        unaryOffsets p.1.1 p.1.2.2.1 p.1.2.2.2 (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2)))
      encCtx (encList (encOption encUnary)) := hoff.comp (ComputableInPolyTime.fst _ _)
  have hr : ComputableInPolyTime
      (fun p : Graph1D × ℕ => (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2)).getD p.2 p.1.1)
      encCtx encUnary :=
    (ComputableInPolyTime.optionGetDWithInput (poly_listGet? hcompC hv) hN).of_enc_eq fun p =>
      congrArg encUnary (List.getD_eq_getElem?_getD ..).symm
  have hav : ComputableInPolyTime
      (fun p : Graph1D × ℕ =>
        ((unaryOffsets p.1.1 p.1.2.2.1 p.1.2.2.2 (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2))).getD
          p.2 none).getD p.1.1) encCtx encUnary :=
    ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.listGetDWithInput hoffC hv none) hN
  have hfind : ComputableInPolyTime
      (fun p : Graph1D × ℕ =>
        p.1.2.1.find? fun u =>
          (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2)).getD u p.1.1 ==
            (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2)).getD p.2 p.1.1)
      encCtx (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))) ?_
    have hcompQ := hcompC.comp (ComputableInPolyTime.fst encCtx encUnary)
    have hNQ := hN.comp (ComputableInPolyTime.fst encCtx encUnary)
    have hrQ := hr.comp (ComputableInPolyTime.fst encCtx encUnary)
    have huQ := ComputableInPolyTime.snd encCtx encUnary
    have hgetU : ComputableInPolyTime
        (fun q : (Graph1D × ℕ) × ℕ =>
          (compRoots q.1.1.1 (q.1.1.2.2.1 ++ q.1.1.2.2.2)).getD q.2 q.1.1.1)
        (encPair encCtx encUnary) encUnary :=
      (ComputableInPolyTime.optionGetDWithInput (poly_listGet? hcompQ huQ) hNQ).of_enc_eq fun q =>
        congrArg encUnary (List.getD_eq_getElem?_getD ..).symm
    exact ComputableInPolyTime.unary_beq hgetU hrQ
  have hminO : ComputableInPolyTime
      (fun p : Graph1D × ℕ =>
        (List.range p.1.1).foldl (fun acc w =>
          if (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2)).getD w p.1.1 ==
              (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2)).getD p.2 p.1.1
          then min acc (((unaryOffsets p.1.1 p.1.2.2.1 p.1.2.2.2
            (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2))).getD w none).getD p.1.1)
          else acc) (2 * p.1.1)) encCtx encUnary := by
    have h2N : ComputableInPolyTime (fun p : Graph1D × ℕ => 2 * p.1.1) encCtx encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hN
    refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
      (encB := encUnary) (encP := encCtx) ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hN) h2N ?_ (B := fun p => 2 * p.1.1) h2N.polyBounded ?_
    · let encS := encPair (encPair encCtx encUnary) encUnary
      have hctxS : ComputableInPolyTime (fun q : ((Graph1D × ℕ) × ℕ) × ℕ => q.1.1) encS encCtx :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have haccS : ComputableInPolyTime (fun q : ((Graph1D × ℕ) × ℕ) × ℕ => q.1.2) encS encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hwS : ComputableInPolyTime (fun q : ((Graph1D × ℕ) × ℕ) × ℕ => q.2) encS encUnary :=
        ComputableInPolyTime.snd _ _
      have hcompS := hcompC.comp hctxS
      have hoffS := hoffC.comp hctxS
      have hNS := hN.comp hctxS
      have hrS := hr.comp hctxS
      have hgetW : ComputableInPolyTime
          (fun q : ((Graph1D × ℕ) × ℕ) × ℕ =>
            (compRoots q.1.1.1.1 (q.1.1.1.2.2.1 ++ q.1.1.1.2.2.2)).getD q.2 q.1.1.1.1)
          encS encUnary :=
        (ComputableInPolyTime.optionGetDWithInput (poly_listGet? hcompS hwS) hNS).of_enc_eq
          fun q => congrArg encUnary (List.getD_eq_getElem?_getD ..).symm
      have hoffW : ComputableInPolyTime
          (fun q : ((Graph1D × ℕ) × ℕ) × ℕ =>
            ((unaryOffsets q.1.1.1.1 q.1.1.1.2.2.1 q.1.1.1.2.2.2
              (compRoots q.1.1.1.1 (q.1.1.1.2.2.1 ++ q.1.1.1.2.2.2))).getD q.2 none).getD
              q.1.1.1.1) encS encUnary :=
        ComputableInPolyTime.optionGetDWithInput
          (ComputableInPolyTime.listGetDWithInput hoffS hwS none) hNS
      have hminS : ComputableInPolyTime
          (fun q : ((Graph1D × ℕ) × ℕ) × ℕ =>
            min q.1.2 (((unaryOffsets q.1.1.1.1 q.1.1.1.2.2.1 q.1.1.1.2.2.2
              (compRoots q.1.1.1.1 (q.1.1.1.2.2.1 ++ q.1.1.1.2.2.2))).getD q.2 none).getD
              q.1.1.1.1)) encS encUnary :=
        (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le.comp (haccS.prod hoffW)) haccS
          hoffW).of_enc_eq fun q => congrArg encUnary <| by
            split_ifs with h
            · exact Nat.min_eq_left (of_decide_eq_true h)
            · have hnot : ¬ (q.1.2 ≤ (((unaryOffsets q.1.1.1.1 q.1.1.1.2.2.1 q.1.1.1.2.2.2
                  (compRoots q.1.1.1.1 (q.1.1.1.2.2.1 ++ q.1.1.1.2.2.2))).getD q.2 none).getD
                  q.1.1.1.1)) := by
                simpa [Function.comp_apply, decide_eq_true_eq] using h
              exact Nat.min_eq_right (Nat.le_of_not_le hnot)
      exact ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hgetW hrS) hminS haccS
    · intro p i _
      simp only [encUnary_apply, List.length_replicate]
      have hmono : ∀ (l : List ℕ) (a : ℕ),
          l.foldl (fun acc w =>
            if (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2)).getD w p.1.1 ==
                (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2)).getD p.2 p.1.1
            then min acc (((unaryOffsets p.1.1 p.1.2.2.1 p.1.2.2.2
              (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2))).getD w none).getD p.1.1)
            else acc) a ≤ a := by
        intro l; induction l with
        | nil => intro a; exact le_rfl
        | cons w rest ih => intro a; refine (ih _).trans ?_; dsimp only; split_ifs <;> omega
      exact hmono _ _
  have h1av : ComputableInPolyTime
      (fun p : Graph1D × ℕ =>
        1 + ((unaryOffsets p.1.1 p.1.2.2.1 p.1.2.2.2
          (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2))).getD p.2 none).getD p.1.1)
      encCtx encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hav
  have hfoIdx : ComputableInPolyTime
      (fun p : Graph1D × ℕ =>
        (p.1.2.1.find? fun u =>
          (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2)).getD u p.1.1 ==
            (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2)).getD p.2 p.1.1).getD 0)
      encCtx encUnary :=
    ComputableInPolyTime.optionGetDWithInput hfind (ComputableInPolyTime.const 0)
  have hfoOff : ComputableInPolyTime
      (fun p : Graph1D × ℕ =>
        ((unaryOffsets p.1.1 p.1.2.2.1 p.1.2.2.2
          (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2))).getD ((p.1.2.1.find? fun u =>
            (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2)).getD u p.1.1 ==
              (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2)).getD p.2 p.1.1).getD 0) none).getD
          p.1.1) encCtx encUnary :=
    ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.listGetDWithInput hoffC hfoIdx none) hN
  have hres : ComputableInPolyTime
      (fun p : Graph1D × ℕ =>
        let r := (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2)).getD p.2 p.1.1
        let av := ((unaryOffsets p.1.1 p.1.2.2.1 p.1.2.2.2
          (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2))).getD p.2 none).getD p.1.1
        let fo := p.1.2.1.find? fun u =>
          (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2)).getD u p.1.1 == r
        if fo.isSome then
          1 + av - ((unaryOffsets p.1.1 p.1.2.2.1 p.1.2.2.2
            (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2))).getD (fo.getD 0) none).getD p.1.1
        else
          1 + av - (List.range p.1.1).foldl (fun acc w =>
            if (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2)).getD w p.1.1 == r
            then min acc (((unaryOffsets p.1.1 p.1.2.2.1 p.1.2.2.2
              (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2))).getD w none).getD p.1.1)
            else acc) (2 * p.1.1)) encCtx encUnary :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.optionIsSome hfind)
      (ComputableInPolyTime.unary_sub' h1av hfoOff)
      (ComputableInPolyTime.unary_sub' h1av hminO)
  exact hres.of_enc_eq fun p => congrArg encUnary <| by
    dsimp only
    cases hfo : p.1.2.1.find? (fun u =>
        (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2)).getD u p.1.1 ==
          (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2)).getD p.2 p.1.1) <;> simp

/-- Correctness of `solve1DUnary`: whenever a positive valuation `H : ℕ → ℕ+` satisfies all
origin, equality, and increment constraints, `solve1DUnary` returns a valid positive valuation
bounded by `2 * N + 1`. -/
theorem solve1DUnary_spec (g : Graph1D)
    (horig : ∀ u ∈ g.2.1, u < g.1)
    (heqE : ∀ e ∈ g.2.2.1, e.1 < g.1 ∧ e.2 < g.1)
    (hincE : ∀ e ∈ g.2.2.2, e.1 < g.1 ∧ e.2 < g.1)
    (H : ℕ → ℕ+)
    (hHO : ∀ u ∈ g.2.1, (H u).val = 1)
    (hHEq : ∀ e ∈ g.2.2.1, (H e.2).val = (H e.1).val)
    (hHInc : ∀ e ∈ g.2.2.2, (H e.2).val = (H e.1).val + 1) :
    let res := solve1DUnary g
    res.length = g.1 ∧
    (∀ v < g.1, 1 ≤ res.getD v 0 ∧ res.getD v 0 ≤ 2 * g.1 + 1) ∧
    (∀ u ∈ g.2.1, res.getD u 0 = 1) ∧
    (∀ e ∈ g.2.2.1, res.getD e.2 0 = res.getD e.1 0) ∧
    (∀ e ∈ g.2.2.2, res.getD e.2 0 = res.getD e.1 0 + 1) := by
  intro res
  set N := g.1
  set origs := g.2.1
  set eqE := g.2.2.1
  set incE := g.2.2.2
  let edges := eqE ++ incE
  have hedge : ∀ e ∈ edges, e.1 < N ∧ e.2 < N := fun e he => by
    rcases List.mem_append.mp he with h | h
    · exact heqE e h
    · exact hincE e h
  let comp := compRoots N edges
  obtain ⟨hcompLt, hcompReach, hcompMin, hcompEq⟩ := compRoots_spec N edges hedge
  have hdispBound : ∀ k u v, UndirReach N edges k u v →
      ((H v).val : ℤ) - ((H u).val : ℤ) ≤ k ∧ ((H u).val : ℤ) - ((H v).val : ℤ) ≤ k := by
    intro k u v hr; induction hr with
    | refl _ _ => simp
    | step _ _ he ih =>
      rcases he with h | h
      · rcases List.mem_append.mp h with h1 | h2
        · have := hHEq _ h1; dsimp only at this; omega
        · have := hHInc _ h2; dsimp only at this; omega
      · rcases List.mem_append.mp h with h1 | h2
        · have := hHEq _ h1; dsimp only at this; omega
        · have := hHInc _ h2; dsimp only at this; omega
  have hdispLtN : ∀ u v k, UndirReach N edges k u v →
      ((H v).val : ℤ) - ((H u).val : ℤ) < N ∧ ((H u).val : ℤ) - ((H v).val : ℤ) < N := by
    intro u v k hr
    obtain ⟨k', hk', hr'⟩ := undirReach_simple hr
    have := hdispBound k' u v hr'
    omega
  let init := (List.range N).map fun v => if comp.getD v N == v then some N else none
  let O (t : ℕ) : List (Option ℕ) := (unaryOffStep N eqE incE)^[t] init
  have hOlen : ∀ t, (O t).length = N := fun t => by
    cases t with
    | zero => simp [O, init]
    | succ t =>
      rw [show O (t + 1) = unaryOffStep N eqE incE (O t) from Function.iterate_succ_apply' ..]
      exact unaryOffStep_length _ _ _ _
  have hOsound : ∀ t v a, v < N → (O t).getD v none = some a →
      (a : ℤ) - (N : ℤ) = ((H v).val : ℤ) - ((H (comp.getD v N)).val : ℤ) ∧ a ≤ 2 * N := by
    intro t; induction t with
    | zero =>
      intro v a hv ha
      rw [List.getD_eq_getElem _ _ (by simp [O, init, hv])] at ha
      simp only [O, Function.iterate_zero_apply, init, List.getElem_map, List.getElem_range] at ha
      split_ifs at ha with hcv
      · have hceq : comp.getD v N = v := beq_iff_eq.mp hcv
        injection ha with h; subst h; rw [hceq]; exact ⟨by omega, by omega⟩
    | succ t ih =>
      intro v a hv ha
      rw [show O (t + 1) = unaryOffStep N eqE incE (O t) from Function.iterate_succ_apply' ..] at ha
      rw [List.getD_eq_getElem _ _ (by rw [unaryOffStep_length]; exact hv)] at ha
      simp only [unaryOffStep, List.getElem_map, List.getElem_range] at ha
      cases hcur : (O t).getD v none with
      | some b =>
        rw [hcur] at ha; injection ha with h; subst h; exact ih v b hv hcur
      | none =>
        rw [hcur] at ha
        have hfoldEq : ∀ (l : List (ℕ × ℕ)) (hl : ∀ e ∈ l, e ∈ eqE) (acc0 : Option ℕ),
            (∀ b, acc0 = some b →
              (b : ℤ) - (N : ℤ) = ((H v).val : ℤ) - ((H (comp.getD v N)).val : ℤ) ∧ b ≤ 2 * N) →
            ∀ b, l.foldl (fun acc e =>
              match acc with
              | some x => some x
              | none =>
                if e.2 == v then (O t).getD e.1 none
                else if e.1 == v then (O t).getD e.2 none
                else none) acc0 = some b →
              (b : ℤ) - (N : ℤ) = ((H v).val : ℤ) - ((H (comp.getD v N)).val : ℤ) ∧ b ≤ 2 * N := by
          intro l; induction l with
          | nil => intro _ _ h b hb; exact h b hb
          | cons e rest ihL =>
            intro hl acc0 hacc0
            apply ihL (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
            cases acc0 with
            | some x => exact hacc0
            | none =>
              have he : e ∈ eqE := hl e List.mem_cons_self
              have ⟨h1, h2⟩ := heqE e he
              have hHe : (H e.2).val = (H e.1).val := hHEq e he
              intro b hb; dsimp only at hb; split_ifs at hb with he2 he1
              · have he2' : e.2 = v := beq_iff_eq.mp he2
                have hce : comp.getD e.1 N = comp.getD v N := hcompEq e.1 v 1
                  (.step (.refl e.1 h1) hv (.inl (he2' ▸ List.mem_append_left _ he)))
                obtain ⟨hs, hle⟩ := ih e.1 b h1 hb
                rw [hce] at hs; rw [he2'] at hHe; exact ⟨by omega, hle⟩
              · have he1' : e.1 = v := beq_iff_eq.mp he1
                have hce : comp.getD e.2 N = comp.getD v N := hcompEq e.2 v 1
                  (.step (.refl e.2 h2) hv (.inr (he1' ▸ List.mem_append_left _ he)))
                obtain ⟨hs, hle⟩ := ih e.2 b h2 hb
                rw [hce] at hs; rw [he1'] at hHe; exact ⟨by omega, hle⟩
        have hfoldInc : ∀ (l : List (ℕ × ℕ)) (hl : ∀ e ∈ l, e ∈ incE) (acc0 : Option ℕ),
            (∀ b, acc0 = some b →
              (b : ℤ) - (N : ℤ) = ((H v).val : ℤ) - ((H (comp.getD v N)).val : ℤ) ∧ b ≤ 2 * N) →
            ∀ b, l.foldl (fun acc e =>
              match acc with
              | some x => some x
              | none =>
                if e.2 == v then ((O t).getD e.1 none).map fun x => min (2 * N) (x + 1)
                else if e.1 == v then ((O t).getD e.2 none).map fun x => x - 1
                else none) acc0 = some b →
              (b : ℤ) - (N : ℤ) = ((H v).val : ℤ) - ((H (comp.getD v N)).val : ℤ) ∧ b ≤ 2 * N := by
          intro l; induction l with
          | nil => intro _ _ h b hb; exact h b hb
          | cons e rest ihL =>
            intro hl acc0 hacc0
            apply ihL (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
            cases acc0 with
            | some x => exact hacc0
            | none =>
              have he : e ∈ incE := hl e List.mem_cons_self
              have ⟨h1, h2⟩ := hincE e he
              have hHi : (H e.2).val = (H e.1).val + 1 := hHInc e he
              intro b hb; dsimp only at hb; split_ifs at hb with he2 he1
              · have he2' : e.2 = v := beq_iff_eq.mp he2
                obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hb
                have hce : comp.getD e.1 N = comp.getD v N := hcompEq e.1 v 1
                  (.step (.refl e.1 h1) hv (.inl (he2' ▸ List.mem_append_right _ he)))
                obtain ⟨hs, _⟩ := ih e.1 x h1 hx
                rw [hce] at hs; rw [he2'] at hHi
                obtain ⟨kv, hrv⟩ := hcompReach v hv
                have hdl := hdispLtN _ v kv hrv
                change ((H v).val : ℤ) - ((H (comp.getD v N)).val : ℤ) < N ∧ _ at hdl
                have hxle : x + 1 ≤ 2 * N := by omega
                rw [Nat.min_eq_right hxle]; exact ⟨by omega, hxle⟩
              · have he1' : e.1 = v := beq_iff_eq.mp he1
                obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hb
                have hce : comp.getD e.2 N = comp.getD v N := hcompEq e.2 v 1
                  (.step (.refl e.2 h2) hv (.inr (he1' ▸ List.mem_append_right _ he)))
                obtain ⟨hs, hle⟩ := ih e.2 x h2 hx
                rw [hce] at hs; rw [he1'] at hHi
                obtain ⟨kv, hrv⟩ := hcompReach v hv
                have hdl := hdispLtN _ v kv hrv
                change _ ∧ ((H (comp.getD v N)).val : ℤ) - ((H v).val : ℤ) < N at hdl
                have hxpos : 1 ≤ x := by omega
                exact ⟨by omega, by omega⟩
        cases hfe : eqE.foldl (fun acc e =>
            match acc with
            | some x => some x
            | none =>
              if e.2 == v then (O t).getD e.1 none
              else if e.1 == v then (O t).getD e.2 none
              else none) none with
        | some b =>
          simp only [hfe] at ha; injection ha with h; subst h
          exact hfoldEq eqE (fun _ h => h) none (fun _ h => by cases h) b hfe
        | none =>
          simp only [hfe] at ha
          exact hfoldInc incE (fun _ h => h) none (fun _ h => by cases h) a ha
  have hOtotal : ∀ t v, v < N → UndirReach N edges t (comp.getD v N) v →
      ((O t).getD v none).isSome = true := by
    intro t; induction t with
    | zero =>
      intro v hv hr
      have h0eq : ∀ u w, UndirReach N edges 0 u w → u = w := fun _ _ h => by cases h; rfl
      have hcv : comp.getD v N = v := h0eq _ _ hr
      rw [List.getD_eq_getElem _ _ (by simp [O, init, hv])]
      simp only [O, Function.iterate_zero_apply, init, List.getElem_map, List.getElem_range]
      simp only [beq_iff_eq.mpr hcv, ↓reduceIte]; rfl
    | succ t ih =>
      intro v hv hr
      cases hr with
      | @step _ _ w _ hprev _ he =>
        have hw : w < N := undirReach_lt_right hprev
        have hcw : comp.getD w N = comp.getD v N :=
          hcompEq w v 1 (.step (.refl w hw) hv he)
        have hws : ((O t).getD w none).isSome = true := ih w hw (hcw ▸ hprev)
        have hws' : ((O t)[w]?.getD none).isSome = true := by
          simpa [List.getD_eq_getElem?_getD] using hws
        rw [show O (t + 1) = unaryOffStep N eqE incE (O t) from Function.iterate_succ_apply' ..]
        rw [List.getD_eq_getElem _ _ (by rw [unaryOffStep_length]; exact hv)]
        simp only [unaryOffStep, List.getElem_map, List.getElem_range]
        cases hcur : (O t).getD v none with
        | some _ => rfl
        | none =>
          have hfold_isSome : ∀ {α : Type} (l : List α) (f : α → Option ℕ) (init : Option ℕ),
              (init.isSome = true ∨ ∃ x ∈ l, (f x).isSome = true) →
              (l.foldl (fun acc x => match acc with | some a => some a | none => f x) init).isSome =
                true := by
            intro α l f; induction l with
            | nil =>
              intro init h
              rcases h with h | ⟨_, h, _⟩
              · exact h
              · cases h
            | cons x rest ihL =>
              intro init h; apply ihL
              cases init with
              | some a => exact .inl rfl
              | none =>
                rcases h with h | ⟨y, hy, hfy⟩
                · simp at h
                · rcases List.mem_cons.mp hy with rfl | hrest
                  · exact .inl hfy
                  · exact .inr ⟨y, hrest, hfy⟩
          cases hfe : eqE.foldl (fun acc e =>
              match acc with
              | some x => some x
              | none =>
                if e.2 == v then (O t).getD e.1 none
                else if e.1 == v then (O t).getD e.2 none
                else none) none with
          | some _ => rfl
          | none =>
            rcases he with he1 | he2
            · rcases List.mem_append.mp he1 with hEqm | hIncm
              · exfalso
                have h := hfold_isSome eqE (fun e =>
                    if e.2 == v then (O t).getD e.1 none
                    else if e.1 == v then (O t).getD e.2 none else none) none
                  (.inr ⟨(w, v), hEqm, by simp [hws']⟩)
                rw [hfe] at h; simp at h
              · exact hfold_isSome incE (fun e =>
                    if e.2 == v then ((O t).getD e.1 none).map fun x => min (2 * N) (x + 1)
                    else if e.1 == v then ((O t).getD e.2 none).map fun x => x - 1 else none) none
                  (.inr ⟨(w, v), hIncm, by
                    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hws'
                    simp [ha]⟩)
            · rcases List.mem_append.mp he2 with hEqm | hIncm
              · exfalso
                have h := hfold_isSome eqE (fun e =>
                    if e.2 == v then (O t).getD e.1 none
                    else if e.1 == v then (O t).getD e.2 none else none) none
                  (.inr ⟨(v, w), hEqm, by
                    by_cases hvw : w = v
                    · subst hvw; simp [hws']
                    · simp [hvw, hws']⟩)
                rw [hfe] at h; simp at h
              · exact hfold_isSome incE (fun e =>
                    if e.2 == v then ((O t).getD e.1 none).map fun x => min (2 * N) (x + 1)
                    else if e.1 == v then ((O t).getD e.2 none).map fun x => x - 1 else none) none
                  (.inr ⟨(v, w), hIncm, by
                    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hws'
                    by_cases hvw : w = v
                    · subst hvw; simp [ha]
                    · simp [hvw, ha]⟩)
  have hOmono : ∀ t1 t2 v, t1 ≤ t2 → v < N → ((O t1).getD v none).isSome = true →
      ((O t2).getD v none).isSome = true := by
    intro t1 t2 v hle hv h1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => exact h1
    | succ d ih =>
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (ih (Nat.le_add_right t1 d))
      have ha' : (O (t1 + d))[v]?.getD none = some a := by
        simpa [List.getD_eq_getElem?_getD] using ha
      rw [show O (t1 + (d + 1)) = unaryOffStep N eqE incE (O (t1 + d)) from
        Function.iterate_succ_apply' ..]
      rw [List.getD_eq_getElem _ _ (by rw [unaryOffStep_length]; exact hv)]
      simp [unaryOffStep, ha']
  have hoffSpec : ∀ v < N, ∃ a, (O N).getD v none = some a ∧
      (a : ℤ) - (N : ℤ) = ((H v).val : ℤ) - ((H (comp.getD v N)).val : ℤ) ∧ a ≤ 2 * N := by
    intro v hv
    obtain ⟨k, hr⟩ := hcompReach v hv
    obtain ⟨k', hk', hr'⟩ := undirReach_simple hr
    have his := hOmono k' N v (by omega) hv (hOtotal k' v hv hr')
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp his
    exact ⟨a, ha, hOsound N v a hv ha⟩
  have hresGet : ∀ v < N, res.getD v 0 =
      let r := comp.getD v N
      let av := ((O N).getD v none).getD N
      match origs.find? fun u => comp.getD u N == r with
      | some u0 => 1 + av - ((O N).getD u0 none).getD N
      | none =>
        let minO := (List.range N).foldl (fun acc w =>
          if comp.getD w N == r then min acc (((O N).getD w none).getD N) else acc) (2 * N)
        1 + av - minO := by
    intro v hv
    rw [List.getD_eq_getElem _ _ (by simp [res, solve1DUnary, N, hv])]
    simp [res, solve1DUnary, O, init, comp, edges, N, origs, eqE, incE, unaryOffsets]
  have hminSpec : ∀ r, (∃ v < N, comp.getD v N = r) →
      let minO := (List.range N).foldl (fun acc w =>
        if comp.getD w N == r then min acc (((O N).getD w none).getD N) else acc) (2 * N)
      (∀ w < N, comp.getD w N = r → minO ≤ ((O N).getD w none).getD N) ∧ minO ≤ 2 * N := by
    intro r _
    have hfl : ∀ (l : List ℕ) (initM : ℕ),
        l.foldl (fun acc w =>
          if comp.getD w N == r then min acc (((O N).getD w none).getD N) else acc) initM ≤
          initM ∧
        ∀ w ∈ l, comp.getD w N = r →
          l.foldl (fun acc w =>
            if comp.getD w N == r then min acc (((O N).getD w none).getD N) else acc) initM ≤
            ((O N).getD w none).getD N := by
      intro l; induction l with
      | nil => intro initM; exact ⟨le_rfl, fun _ h => by cases h⟩
      | cons w0 rest ihL =>
        intro initM
        let m1 := if comp.getD w0 N == r then min initM (((O N).getD w0 none).getD N) else initM
        obtain ⟨h1, h2⟩ := ihL m1
        refine ⟨h1.trans (by dsimp only [m1]; split_ifs <;> omega), fun w hw hcw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hrest
        · refine h1.trans ?_
          dsimp only [m1]
          simp only [beq_iff_eq.mpr hcw, ↓reduceIte]
          exact Nat.min_le_right _ _
        · exact h2 w hrest hcw
    obtain ⟨h1, h2⟩ := hfl (List.range N) (2 * N)
    exact ⟨fun w hw hcw => h2 w (List.mem_range.mpr hw) hcw, h1⟩
  have hvalRel : ∀ v < N, ∃ shift : ℤ,
      (∀ w < N, comp.getD w N = comp.getD v N →
        (res.getD w 0 : ℤ) = ((H w).val : ℤ) + shift) ∧
      1 ≤ res.getD v 0 ∧ res.getD v 0 ≤ 2 * N + 1 := by
    intro v hv
    set r := comp.getD v N
    cases hfo : origs.find? (fun u => comp.getD u N == r) with
    | some u0 =>
      have hu0Mem : u0 ∈ origs := List.mem_of_find?_eq_some hfo
      have hu0Lt : u0 < N := horig u0 hu0Mem
      have hcu0 : comp.getD u0 N = r :=
        beq_iff_eq.mp (List.find?_some (p := fun u => comp.getD u N == r) hfo)
      have hHu0 : (H u0).val = 1 := hHO u0 hu0Mem
      obtain ⟨a0, ha0, hspec0, hle0⟩ := hoffSpec u0 hu0Lt
      rw [hcu0] at hspec0
      have hspec0' : (a0 : ℤ) - (N : ℤ) = 1 - ((H r).val : ℤ) := by
        simpa [hHu0] using hspec0
      refine ⟨0, fun w hw hcw => ?_, ?_, ?_⟩
      · obtain ⟨aw, haw, hspecw, _⟩ := hoffSpec w hw
        rw [hresGet w hw]; dsimp only; rw [hcw, hfo]; dsimp only; rw [haw, ha0]
        simp only [Option.getD_some]
        rw [hcw] at hspecw
        change (aw : ℤ) - (N : ℤ) = ((H w).val : ℤ) - ((H r).val : ℤ) at hspecw
        have hpos : 1 ≤ (H w).val := (H w).pos
        have ha0le : a0 ≤ aw := by omega
        change (((1 + aw - a0 : ℕ) : ℤ)) = ((H w).val : ℤ) + 0
        omega
      · obtain ⟨av, hav, hspecv, _⟩ := hoffSpec v hv
        rw [hresGet v hv]; dsimp only; rw [hfo]; dsimp only; rw [hav, ha0]
        simp only [Option.getD_some]
        change (av : ℤ) - (N : ℤ) = ((H v).val : ℤ) - ((H r).val : ℤ) at hspecv
        have hpos : 1 ≤ (H v).val := (H v).pos
        have ha0le : a0 ≤ av := by omega
        change 1 ≤ 1 + av - a0
        omega
      · obtain ⟨av, hav, _, hlev⟩ := hoffSpec v hv
        rw [hresGet v hv]; dsimp only; rw [hfo]; dsimp only; rw [hav, ha0]
        simp only [Option.getD_some]
        change 1 + av - a0 ≤ 2 * N + 1
        omega
    | none =>
      let minO := (List.range N).foldl (fun acc w =>
        if comp.getD w N == r then min acc (((O N).getD w none).getD N) else acc) (2 * N)
      obtain ⟨hminLe, _⟩ := hminSpec r ⟨v, hv, rfl⟩
      refine ⟨1 + (N : ℤ) - ((H r).val : ℤ) - (minO : ℤ), fun w hw hcw => ?_, ?_, ?_⟩
      · obtain ⟨aw, haw, hspecw, _⟩ := hoffSpec w hw
        have hle : minO ≤ aw := by
          have h := hminLe w hw hcw; rw [haw, Option.getD_some] at h; exact h
        rw [hresGet w hw]; dsimp only; rw [hcw, hfo]; dsimp only; rw [haw]
        simp only [Option.getD_some]
        rw [hcw] at hspecw
        change (aw : ℤ) - (N : ℤ) = ((H w).val : ℤ) - ((H r).val : ℤ) at hspecw
        change (((1 + aw - minO : ℕ) : ℤ)) = ((H w).val : ℤ) + _
        omega
      · obtain ⟨av, hav, _, _⟩ := hoffSpec v hv
        have hle : minO ≤ av := by
          have h := hminLe v hv rfl; rw [hav, Option.getD_some] at h; exact h
        rw [hresGet v hv]; dsimp only; rw [hfo]; dsimp only; rw [hav]
        simp only [Option.getD_some]
        change 1 ≤ 1 + av - minO
        omega
      · obtain ⟨av, hav, _, hlev⟩ := hoffSpec v hv
        rw [hresGet v hv]; dsimp only; rw [hfo]; dsimp only; rw [hav]
        simp only [Option.getD_some]
        change 1 + av - minO ≤ 2 * N + 1
        omega
  refine ⟨by simp [res, solve1DUnary, N], fun v hv => ?_, fun u hu => ?_, fun e he => ?_,
      fun e he => ?_⟩
  · obtain ⟨_, _, h1, h2⟩ := hvalRel v hv; exact ⟨h1, h2⟩
  · have huLt := horig u hu
    set r := comp.getD u N
    have hex : ∃ u0, origs.find? (fun x => comp.getD x N == r) = some u0 := by
      cases hf : origs.find? (fun x => comp.getD x N == r) with
      | some u0 => exact ⟨u0, rfl⟩
      | none =>
        have := List.find?_eq_none.mp hf u hu
        simp [r] at this
    obtain ⟨u0, hu0⟩ := hex
    have hu0Mem : u0 ∈ origs := List.mem_of_find?_eq_some hu0
    have hu0Lt := horig u0 hu0Mem
    have hcu0 : comp.getD u0 N = r :=
      beq_iff_eq.mp (List.find?_some (p := fun x => comp.getD x N == r) hu0)
    obtain ⟨au, hau, hspecu, _⟩ := hoffSpec u huLt
    obtain ⟨a0, ha0, hspec0, _⟩ := hoffSpec u0 hu0Lt
    rw [hresGet u huLt]; dsimp only; rw [hu0]; dsimp only; rw [hau, ha0]
    simp only [Option.getD_some]
    rw [hcu0] at hspec0
    change (au : ℤ) - (N : ℤ) = ((H u).val : ℤ) - ((H r).val : ℤ) at hspecu
    have h1 := hHO u hu; have h2 := hHO u0 hu0Mem
    have heq : au = a0 := by omega
    change 1 + au - a0 = 1
    omega
  · have ⟨h1, h2⟩ := heqE e he
    have hce : comp.getD e.2 N = comp.getD e.1 N :=
      hcompEq e.2 e.1 1 (.step (.refl e.2 h2) h1 (.inr (List.mem_append_left _ he)))
    obtain ⟨shift, hsh, _, _⟩ := hvalRel e.1 h1
    have h1' := hsh e.1 h1 rfl
    have h2' := hsh e.2 h2 hce
    have := hHEq e he; omega
  · have ⟨h1, h2⟩ := hincE e he
    have hce : comp.getD e.2 N = comp.getD e.1 N :=
      hcompEq e.2 e.1 1 (.step (.refl e.2 h2) h1 (.inr (List.mem_append_right _ he)))
    obtain ⟨shift, hsh, _, _⟩ := hvalRel e.1 h1
    have h1' := hsh e.1 h1 rfl
    have h2' := hsh e.2 h2 hce
    have := hHInc e he; omega

end GridCoordSolvers1D

end Papers.arxiv_2504_04639
